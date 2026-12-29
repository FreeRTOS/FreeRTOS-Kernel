# Arm Cortex-R82 FreeRTOS Kernel Port

# Overview

- This directory contains the FreeRTOS Kernel port for Arm Cortex-R82 based on Armv8-R AArch64 architecture.
- It provides the portable layer required by the kernel to run on this architecture.

# Supported toolchains

The port is supported and tested on the following toolchains:

  * Arm Compiler for Embedded v6.23 (armclang).
  * Arm GNU toolchain v14.2.

# Cache Coherency

- This port assumes the hardware or model is fully cache coherent.
- The port does not perform cache maintenance for shared buffers.
- If your hardware or model doesn't support full cache coherency, you must handle cache clean/invalidate operations, memory attributes, and any additional barriers in your BSP/application (especially around shared-memory regions).

# MPU Support

- This port supports the FreeRTOS MPU on both single-core and SMP (multi-core) configurations. Enable via `configENABLE_MPU = 1`; the port programs MPU regions per task on each active core.

- Minimum MPU granularity and alignment: 64 bytes. Ensure any user‑defined region base and size are 64‑byte aligned.

## Privileged services

- Interrupt control and critical sections are EL1-only. The interrupt-control
  SVCs (107, 108 and 110-112), scheduler-start SVC (106) and system-call-exit SVC
  (104) check the saved exception level of the caller. Kernel implementations of
  MPU system calls run at EL1 and can use these services even when the calling
  task is unprivileged.
- EL0 tasks can yield (105), query their core (109) or task privilege (113), and
  enter the validated MPU system-call wrappers. Unknown, retired and
  unauthorised SVCs take a software-fault path: they never return to the
  instruction following the SVC. Invalid wrapper entry and unavailable syscall
  implementations also take this path. Calling interrupt-control macros from
  EL0 is not a supported way to establish a critical section.
- SVCs 114-117 are retired. Task deletion must use the privileged MPU wrapper,
  including its kernel-object handle cleanup.
- Cross-core yields use the privileged `vInterruptCore()` helper, which accepts
  a core index and generates SGI 0. It checks the index against
  `configNUMBER_OF_CORES` and the 16-bit target list. The port assumes core indices
  are Aff0 values 0-15 with Aff1-Aff3 zero.
- On **every core**, call `vSetupMPU()` and `vEnableMPU()` before starting tasks.
  `vEnableMPU()` clears `SCTLR_EL1.UMA` so EL0 cannot bypass SVC checks by accessing
  DAIF directly. Privileged application code must preserve this setting.

### Rejected-SVC fault policy

The port calls `xApplicationInvalidSVCHandler(svc, fault_address, saved_pstate)`
at EL1 on the exception stack, with interrupts masked. The address identifies
the SVC instruction, not its following instruction. The weak default returns
`pdFALSE`, causing the calling core to stop with interrupts masked, even when
`configASSERT` is disabled. This does not stop other cores.

An MPU application may provide a privileged override that identifies the
current task from trusted kernel state and records the fault. The hook must not
call FreeRTOS APIs, block, or enable interrupts. Returning `pdTRUE` requests
quarantine of an EL0 task: the port returns to a fixed, stackless EL0 loop with
interrupts unmasked. The original instruction stream is never resumed; the hook
cannot supply an alternative return address.

Subsequent recovery, including whether to delete the quarantined task, is
application policy. Any FreeRTOS operations must be deferred to an appropriate
task context. Applications must give their supervisor sufficient priority and
handle resources held by the faulting task. The
[extended-MPU demo](https://github.com/FreeRTOS/FreeRTOS-Partner-Supported-Demos/tree/main/CORTEX_R82_SMP_EXTENDED_MPU_FVP_GCC_ARMCLANG)
provides an example of application-managed task fault recovery.

Faults originating at EL1 always stop the calling core after the diagnostic
hook, irrespective of its return value, because kernel state may be incomplete.

# SMP Multicore Bring-up

For SMP systems using this port, the application only needs to start the scheduler on the primary core and issue an SVC from each secondary core once they are online. The kernel coordinates the rest and ensures all cores are properly managed.

- Developer-facing summary: call `vTaskStartScheduler()` on the primary core; each secondary core, in its **reset handler**, performs its local init and then issues an SVC (immediate value `106`) to hand off to the kernel. The port will bring all cores under the scheduler.

Primary core flow:

1. Perform core-specific and shared initialization (e.g., set EL1 stack pointer, zero-initialize `.bss`).
2. Jump to `main()`, create user tasks, optionally pin tasks to specific cores.
3. Call `vTaskStartScheduler()` which invokes `xPortStartScheduler()`.
4. `xPortStartScheduler()` configures the primary core tick timer and signals secondary cores that shared init is complete using the `ucPrimaryCoreInitDoneFlag` variable.
5. Wait until all secondary cores report as brought up.
6. Once all cores are up, call `vPortRestoreContext()` to schedule the first task on the primary core.

Secondary core flow (to be done in each core’s reset handler):

1. Perform core-specific initialization (e.g., set EL1 stack pointer).
2. Wait for the primary core's signal that shared initialization is complete (i.e., `ucPrimaryCoreInitDoneFlag` set to 1).
3. Update `VBAR_EL1` from the boot vector table to the FreeRTOS vector table.
4. Initialise the GIC redistributor and enable SGIs so interrupts from the primary core are receivable. In MPU builds, call `vSetupMPU()` on this core.
5. Signal the primary that this secondary is ready by setting its flag in the `ucSecondaryCoresReadyFlags` array. In MPU builds, call `vEnableMPU()` on this core before starting a task.
6. Issue an SVC with immediate value `106` (i.e., `portSVC_START_FIRST_TASK`) to enter `FreeRTOS_SWI_Handler` and restore the first task's context on this core.
