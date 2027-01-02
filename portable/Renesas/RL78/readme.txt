For the latest information on supported RL78 MCUs and port limitations,
please refer to the "About RL78 FreeRTOS" page in the Renesas
FreeRTOS-Kernel GitHub Wiki:

https://github.com/renesas/FreeRTOS-Kernel/wiki/About-RL78-FreeRTOS

For more information about Renesas RL78 MCUs, please visit the following URL:

https://www.renesas.com/products/microcontrollers-microprocessors/rl78-low-power-8-16-bit-mcus

For general information about ISR wrappers, refer to the following
FreeRTOS documentation for the RL78 IAR port:

https://www.freertos.org/Documentation/02-Kernel/03-Supported-devices/04-Demos/Renesas/RTOS_RL78_IAR_Demos#writing-interrupt-service-routines

For CC-RL-specific ISR context-switching requirements, refer to:
https://github.com/renesas/FreeRTOS-Kernel/issues/21

--------------------------------------------------------------------------------

Limitations of the Renesas/RL78 port

Note:
The following limitations are provided for convenience.
For the latest information, please refer to the GitHub Wiki linked above.

* Interrupt nesting is not supported.

* FreeRTOS tasks use register bank 0.
  Do not change the register bank after the scheduler has started.

* The tickless idle mode is not supported.
  https://www.freertos.org/Documentation/02-Kernel/02-Kernel-features/07-Lower-power-support

* The pvParameters argument passed to a task is limited to a 16-bit near pointer.
  The pointer must reference an object located in the near data address space.
  Do not pass a far pointer, including a pointer to an object located in far ROM,
  through pvParameters, because the upper address bits are not preserved by this port.

* Context switching from an ISR is selected by configREQUIRE_ASM_ISR_WRAPPER.
  https://github.com/renesas/FreeRTOS-Kernel/issues/21

* When requesting a context switch from an ISR,
  portYIELD_FROM_ISR() must be called as the last operation in the ISR.

* Do not request a context switch within a critical section.
