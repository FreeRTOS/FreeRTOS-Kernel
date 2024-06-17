# FreeRTOS SMP Granular Locks — Design

## Introduction

Historically, the SMP FreeRTOS kernel has implemented critical sections using a "Global Locking" approach, where all kernel data is protected by a single pair of spinlocks (the Task Lock and ISR Lock). Every critical section contests for this pair of spinlocks, even when the sections protect unrelated data.

This document describes the **"Dual Spinlock With Data Group Locking"** scheme that replaces global locking with per-data-group locks. The goal is to reduce contention between concurrent operations on independent kernel objects (queues, event groups, stream buffers, etc.) so that the SMP kernel scales better with the number of cores.

Granular locking is opt-in via the new port-layer configuration `portUSING_GRANULAR_LOCKS`. With it disabled the kernel behaves as before, except for the changes listed in *Builds Without Granular Locks*; with it enabled the per-data-group locks described below are used.

### Status

- Implemented in the kernel against `configNUMBER_OF_CORES > 1` builds.
- Tested with the ESP-IDF FreeRTOS unit tests on three dual-core Espressif chips: ESP32 (Xtensa), ESP32-P4 and ESP32-S31 (RISC-V).
- Other ports remain to be updated; reference port macros and the porting checklist are listed in the *Porting Interface* section.

# Data Groups

To make the spinlocks granular, FreeRTOS data will be organized into the following data groups, where each data group is protected by their own set of spinlocks.

- Kernel Data Group
  - All data in `tasks.c` and all event lists (e.g., `xTasksWaitingToSend` and `xTasksWaitingToReceive` in the queue objects)
- Queue Data Group
  - Each queue object (`Queue_t`) is its own data group (excluding the task lists)
- Event Group Data Group
  - Each event group object (`EventGroup_t`) is its own data group (excluding the task lists)
- Stream Buffer Data Group
  - Each stream buffer object (`StreamBuffer_t`) is its own data group (excluding the task lists)
- Timers
  - All data in `timers.c` and timer objects,  belong to the same Timer Data Group
- User/Port Data Groups
  - The user and ports are free to organize their own data in to data groups of their choosing

# Dual Spinlock With Data Group Locking

The **"Dual Spinlock With Data Group Locking"** uses a pair of spinlocks to protect each data group (namely the `xTaskSpinlock` and `xISRSpinlock` spinlocks).

```c
typedef struct
{
    #if ( ( portUSING_GRANULAR_LOCKS == 1 ) && ( configNUMBER_OF_CORES > 1 ) )
        portSPINLOCK_TYPE xTaskSpinlock;
        portSPINLOCK_TYPE xISRSpinlock;
    #endif /* #if ( ( portUSING_GRANULAR_LOCKS == 1 ) && ( configNUMBER_OF_CORES > 1 ) ) */
} xSomeDataGroup_t;
```

However, each data group must also allow for non-deterministic access with interrupts **enabled** by providing a pair of lock/unlock functions. While a data group is locked, tasks on other cores cannot access it. A function that an ISR calls can still run, so a data group that such functions change must also protect the locked section from them. A queue counts the changes made by ISRs and handles them when it is unlocked.

```c
static void prvLockSomeDataGroupForTasks( xSomeDataGroup_t * const pxSomeDataGroup );
static void prvUnlockSomeDataGroupForTasks( xSomeDataGroup_t * const pxSomeDataGroup );
```

In simple terms, the "Dual Spinlock With Data Group Locking" is an extension of the existing dual spinlock (i.e., Task and ISR spinlock) approach used in the SMP FreeRTOS kernel, but replicated across different data groups.

## Data Group Critical Sections (Granular Locks)

A critical section for a data group can be achieved as follows:

- When entering a data group critical section from a task
  1. Disable preemption
  2. Take `xTaskSpinlock` of data group
  3. Disable interrupts
  4. Take `xISRSpinlock` of data group
  5. Increment nesting count
- When entering data group critical section from an ISR
  1. Save the interrupt mask and mask interrupts
  2. Take `xISRSpinlock` of data group
  3. Increment nesting count

When exiting a data group critical section, the spinlocks are released in the reverse order of the entry. A yield requested inside a task critical section is pended, and the exit takes it when it enables preemption.

- When exiting a data group critical section from a task
  1. Release `xISRSpinlock` of data group
  2. Release `xTaskSpinlock` of data group
  3. Decrement nesting count
  4. Re-enable interrupts if nesting count is 0
  5. Enable preemption, which takes a pending yield
- When exiting data group critical section from an ISR
  1. Decrement nesting count
  2. Release `xISRSpinlock` of data group
  3. Restore the interrupt mask saved on entry if nesting count is 0

The kernel data group's critical sections differ in three steps. `vTaskEnterCritical()` disables interrupts before it takes its task spinlock, and does not disable preemption. `vTaskExitCritical()` takes a pending yield itself when the nesting count is 0. `vTaskExitCriticalFromISR()` releases its ISR spinlock before it decrements the nesting count.

Data groups are organized into a hierarchy. Code that holds the lock of one data group takes the lock of another data group only from bottom to top in this hierarchy, never from top to bottom.

```
                                           +-------------------+
                                           | Kernel Data Group |
                                           +-------------------+

  +-------------------+  +---------------------------+ +--------------------------+ +------------------+
  | Queue Data Groups |  | Stream Buffer Data Groups | | Event Groups Data Groups | | Timer Data Group |
  +-------------------+  +---------------------------+ +--------------------------+ +------------------+

+------------------------------------------------------------------------------------------------------+
|                                            User Data Groups                                          |
+------------------------------------------------------------------------------------------------------+
```

Inside the critical section of a data group that interrupts use, code takes only the `xISRSpinlock` of another data group, in the bottom-up order. It does not take the `xTaskSpinlock` of another data group or enter its critical section. Another core can hold that `xTaskSpinlock` with interrupts enabled, and an interrupt on that core can wait for the `xISRSpinlock` of the first data group, so neither core would continue.

Apart from the calls in *Source Specific Changes* that take the locks of the kernel data group, the kernel nests data groups in three places:

- A queue that is a member of a queue set notifies the set inside its own critical section, and takes only the `xISRSpinlock` of the set. The member's critical section is always entered before the set's spinlock.
- When a mutex is given, or a mutex take times out, an inherited priority of the holder is lowered in the kernel's critical section, inside the critical section of the mutex's queue. An interrupt must not take or give a mutex, so no interrupt waits for the `xISRSpinlock` of that queue.
- The timer data group creates the timer queue inside its critical section, which enters the critical section of the new queue. This happens only before the scheduler starts, when no other core holds a lock.

## Data Group Locking

FreeRTOS does not permit walking linked lists while interrupts are disabled to ensure deterministic ISR latency. Therefore, each data group must provide a method of locking so that non-deterministic operations can be executed for a data group. While a data group is locked:

- Preemption is disabled for the current task
- Interrupts remained enabled
- The data group's `xTaskSpinlock` is taken to prevent tasks running on other cores from accessing the data group
- An ISR can still enter the critical section of the data group. A queue records the change of an ISR in its lock counts and handles it when it is unlocked. Event groups and stream buffers do not record ISR accesses. `xEventGroupSetBitsFromISR()` and `xEventGroupClearBitsFromISR()` run in the timer task, and a stream buffer allows only one writer and one reader

The logic of suspending a data group is analogous to the logic of `vTaskSuspendAll()`/`xTaskResumeAll()` and `prvLockQueue()`/`prvUnlockQueue()` in the existing SMP kernel.

How a data group handles ISR accesses while it is locked depends on its type. A queue locks and unlocks as follows:

- Suspension
  1. Disable preemption
  2. Lock the data group
  3. Set a suspension flag that indicates the data group is suspended
  4. Unlock the data group, but keep holding `xTaskSpinlock`
- Resumption
  1. Lock the data group
  2. Clear the suspension flag
  3. Handle all pended accesses from ISRs
  4. Unlock the data group, thus releasing `xTaskSpinlock`

Locking multiple data groups in a nested manner is permitted, meaning if a code path has already locked data group A, it can then lock data group B. This is analogous to nested `vTaskSuspendAll()` calls. Similar to data group locking, deadlocks can be avoided by organizing data groups into a hierarchy.

## Scheduler Suspension

`vTaskSuspendAll()` locks the kernel data group. It takes the kernel's `xTaskSpinlock` and holds it until `xTaskResumeAll()`, as the single kernel lock does without granular locks. Tasks on other cores therefore stay out of kernel critical sections while the scheduler is suspended.

A lock that a task holds while it calls into the kernel is above the kernel data group in the lock order. A task that takes such a lock while it has suspended the scheduler takes the two locks in the reverse order. If a task on another core holds that lock at the same moment and waits for the kernel's `xTaskSpinlock`, each core waits for the spinlock that the other core holds, and neither continues.

The reverse order deadlocks only when another task takes the same lock without a suspension and calls into the kernel while it holds it. It is safe when every task that takes the lock does so only while it has suspended the scheduler. Each of them then waits for the kernel's `xTaskSpinlock` first, so no task holds the lock while it waits for the kernel's. An example is two tasks that suspend the scheduler and then send to and receive from a queue that no other task uses, the pattern of the upstream `dynamic.c` demo. This safe case never holds for software timers, because the kernel's timer task takes the timer queue's lock without a suspension and then suspends the scheduler to wait for a command. Nor does it hold for an event group whose bits are set or cleared with `xEventGroupSetBitsFromISR()` or `xEventGroupClearBitsFromISR()`, because the timer task does that work without a suspension. Two kinds of lock are held across a call into the kernel.

- The data group locks. A queue operation, for example, takes the queue's `xTaskSpinlock` first. When it blocks the calling task, or changes a priority for a mutex, it takes the kernel's `xTaskSpinlock` while it still holds the queue's. A call to the API functions of these objects while the scheduler is suspended takes the locks in the reverse order.
  - queues, semaphores, mutexes and queue sets
  - event groups
  - stream buffers and message buffers
  - software timers, whose API functions send commands to the timer queue
- Locks of other components and of application code. The ESP-IDF ring buffer, for example, holds its own spinlock while it calls `vTaskPlaceOnEventList()` and `xTaskRemoveFromEventList()`, so a call to its API functions while the scheduler is suspended takes the locks in the reverse order as well.

This includes the calls that never block, such as `uxQueueMessagesWaiting()` or `xQueueSend()` with a block time of 0, because they also take the object's lock. Task notifications and the other functions in `task.h` use only the kernel data group. They follow the existing rule that a function that can cause a context switch must not be called while the scheduler is suspended. The `FromISR` functions take only `xISRSpinlock` locks, so an interrupt never takes a task lock in the reverse order. `xEventGroupSetBitsFromISR()` and `xEventGroupClearBitsFromISR()` pass their work to the timer task, which takes the event group's `xTaskSpinlock` without a suspension.

The same applies to code that the kernel itself runs while it has suspended the scheduler.

- the callback of `uxTaskCallForEachTask()`
- the tickless idle hooks `configPRE_SUPPRESS_TICKS_AND_SLEEP_PROCESSING()` and `portSUPPRESS_TICKS_AND_SLEEP()`
- the `traceMALLOC()` and `traceFREE()` macros of the heap implementations

With granular locks the kernel's timer task takes the timer queue's lock before it suspends the scheduler, because the tasks that call the timer API functions take that lock without a suspension, so the reverse order would not be safe there. `prvProcessTimerOrBlockTask()` reads the time with the scheduler running. `vQueueWaitForMessageRestrictedFromTime()` locks the timer queue, suspends the scheduler, and unlocks the queue before it resumes the scheduler. It disables preemption once more before the unlock, so that a deferred suspension or deletion of the timer task does not run inside the suspension. Inside the suspension it works out the ticks that are left since the time was read, and calls `vTaskPlaceOnEventListRestricted()` for them, or does not place the task if none are left. The tick count is frozen only inside that suspension.

Without granular locks there is a single kernel lock, so the order of two locks cannot be reversed, and none of this applies.

`configCHECK_DATA_GROUP_LOCK_ORDER` detects the reverse order. When it is 1, which is the default when `configASSERT()` is defined, `vTaskDataGroupEnterCritical()` and `taskDATA_GROUP_LOCK()` assert that the calling core has not suspended the scheduler. The check fires at the first data group lock taken in a suspension, whether or not another task takes that lock without a suspension, so it finds the order on every run, not only when the timing causes a deadlock. It does not cover the locks of other components. Setting `configCHECK_DATA_GROUP_LOCK_ORDER` to 0 turns the check off, for code that takes the reverse order only where it is safe.

## Thread Safety Check

Under SMP, there are four sources of concurrent access for a particular data group:

- Preempting task on the same core
- Preempting ISR on the same core
- Concurrent task on another core
- Concurrent ISR on another core

This section checks that the data group critical section and locking mechanisms mentioned, ensure thread safety from each concurrent source of access.

- Data Group Critical Section from tasks: Interrupts are disabled, `xTaskSpinlock` and `xISRSpinlock` are taken
  - Task (same core): Context switch cannot occur because interrupts are disabled
  - Task (other cores): The task will spin on `xTaskSpinlock`
  - ISR (same core): Interrupts on the current core are disabled
  - ISR (other cores): ISR will spin on `xISRSpinlock`

- Data Group Critical Sections from ISRs: Interrupts are disabled, `xISRSpinlock` is taken
  - Task (same core): Context switch cannot occur because we are in an ISR
  - Task (other cores): The task will spin on `xISRSpinlock`
  - ISR (same core): Interrupts on the current core are disabled
  - ISR (other cores): ISR will spin on `xISRSpinlock`

- Data Group Locking from tasks: Preemption is disabled, `xTaskSpinlock` is taken
  - Task (same core): Context switch cannot occur because preemption is disabled
  - Task (other cores): The task will spin on `xTaskSpinlock`
  - ISR (same core): Critical section is entered because `xISRSpinlock` is not held. A queue records the access and handles it when it is unlocked
  - ISR (other cores): Same as an ISR on the same core

# Public API Changes

These changes add functions and macros: an application that builds against the SMP kernel without granular locks also builds with granular locks enabled. Changes in behaviour are listed in *Behaviour Changes*.

The kernel files use the following macros, declared in `task.h` with `portUSING_GRANULAR_LOCKS == 1`, for the critical sections and locks of a data group. Each data group passes its own `xTaskSpinlock` and `xISRSpinlock`.

```c
taskDATA_GROUP_ENTER_CRITICAL( pxTaskSpinlock, pxISRSpinlock )
taskDATA_GROUP_EXIT_CRITICAL( pxTaskSpinlock, pxISRSpinlock )
taskDATA_GROUP_ENTER_CRITICAL_FROM_ISR( pxISRSpinlock, puxSavedInterruptStatus )
taskDATA_GROUP_EXIT_CRITICAL_FROM_ISR( uxSavedInterruptStatus, pxISRSpinlock )
taskDATA_GROUP_LOCK( pxTaskSpinlock )
taskDATA_GROUP_UNLOCK( pxTaskSpinlock )
taskDATA_GROUP_PROMOTE_LOCK_TO_CRITICAL( pxISRSpinlock )
taskDATA_GROUP_DEMOTE_CRITICAL_TO_LOCK( pxISRSpinlock )
```

`taskDATA_GROUP_ENTER_CRITICAL()` and `taskDATA_GROUP_LOCK()` are functions in `tasks.c` (`vTaskDataGroupEnterCritical()`, `vTaskDataGroupLock()`), because they check the run state of the calling task. The exit and `FROM_ISR` forms are functions in `tasks.c` as well, which keeps the code size of the call sites small. Ports and applications can create their own data groups with the same macros.

Each kernel file maps its own critical section macros (`queueENTER_CRITICAL()`, `event_groupsENTER_CRITICAL()`, `sbENTER_CRITICAL()`, `tmrENTER_CRITICAL()`) and lock macros to these when granular locks are enabled, and to `taskENTER_CRITICAL()`, the queue lock or the scheduler suspension otherwise. The kernel data group uses `vTaskEnterCritical()` and the related functions:

```c
#if ( portUSING_GRANULAR_LOCKS == 1 )
    #define kernelENTER_CRITICAL()                                    vTaskEnterCritical()
    #define kernelENTER_CRITICAL_FROM_ISR()                           vTaskEnterCriticalFromISR()
    #define kernelEXIT_CRITICAL()                                     vTaskExitCritical()
    #define kernelEXIT_CRITICAL_FROM_ISR( uxSavedInterruptStatus )    vTaskExitCriticalFromISR( uxSavedInterruptStatus )
#else
    #define kernelENTER_CRITICAL()                                    taskENTER_CRITICAL()
    #define kernelENTER_CRITICAL_FROM_ISR()                           taskENTER_CRITICAL_FROM_ISR()
    #define kernelEXIT_CRITICAL()                                     taskEXIT_CRITICAL()
    #define kernelEXIT_CRITICAL_FROM_ISR( uxSavedInterruptStatus )    taskEXIT_CRITICAL_FROM_ISR( uxSavedInterruptStatus )
#endif
```

`taskENTER_CRITICAL()` and `taskEXIT_CRITICAL()` and their `FROM_ISR` forms are still provided for applications, but the kernel files no longer call them with granular locks. The port decides what they protect. A port can implement them as a "user" data group, so that code that relied on them for data shared between tasks stays thread safe. Such a section then does not exclude the kernel data group or any other data group.

# Porting Interface

A port that sets `portUSING_GRANULAR_LOCKS` to 1 provides the following. `FreeRTOS.h` stops the build with an `#error` if one of the spinlock macros is missing, and if `configNUMBER_OF_CORES` is 1, `configUSE_TASK_PREEMPTION_DISABLE` is 0 or `portCRITICAL_NESTING_IN_TCB` is 1.

## Port Config

```c
#define portUSING_GRANULAR_LOCKS        1   /* Enables granular locks. */
#define portCRITICAL_NESTING_IN_TCB     0   /* The port keeps a critical nesting count per core. */
```

With `portCRITICAL_NESTING_IN_TCB == 0` the port provides `portGET_CRITICAL_NESTING_COUNT()`, `portSET_CRITICAL_NESTING_COUNT()`, `portINCREMENT_CRITICAL_NESTING_COUNT()` and `portDECREMENT_CRITICAL_NESTING_COUNT()`, each taking a core ID, as the SMP kernel already requires when the count is not kept in the task control block.

## Spinlocks

```c
#define portSPINLOCK_TYPE                           port_spinlock_t
#define portINIT_SPINLOCK( pxSpinlock )             _port_spinlock_init( pxSpinlock )
#define portINIT_SPINLOCK_STATIC                    PORT_SPINLOCK_STATIC_INIT
#define portGET_SPINLOCK( xCoreID, pxSpinlock )     _port_spinlock_take( xCoreID, pxSpinlock )
#define portRELEASE_SPINLOCK( xCoreID, pxSpinlock ) _port_spinlock_give( xCoreID, pxSpinlock )
```

- `portGET_SPINLOCK()` must let a core take a spinlock it already holds, and `portRELEASE_SPINLOCK()` must then release it the same number of times. The kernel takes a task's TCB spinlock again while it holds it, for example in `vTaskDelete()` of a task that runs on another core.
- `portGET_SPINLOCK()` is called with interrupts enabled for the task spinlock of a data group (`taskDATA_GROUP_LOCK()` and the first step of `vTaskDataGroupEnterCritical()`).
- Taking and releasing a spinlock must order memory as an acquire and a release.

`portENTER_CRITICAL()` and `portEXIT_CRITICAL()` and their `FROM_ISR` forms are what `taskENTER_CRITICAL()` and the others call (see *Public API Changes*).

## Optional

- `portBASE_TYPE_ENTER_CRITICAL()` and `portBASE_TYPE_EXIT_CRITICAL()`: a port that can read a `BaseType_t` sized member atomically defines them. The kernel then uses them for the functions that read one such member, with granular locks too. With the default definitions the kernel takes the data group or kernel critical section instead. A port that defines them away can define `portBASE_TYPE_EXIT_CRITICAL()` as an acquire fence to keep the ordering of the spinlock.

# Source Specific Changes

- Added a `xTaskSpinlock` and `xISRSpinlock` to the data structures of each data group.
- With granular locks, the critical sections of each file take the spinlocks of the data group they change instead of the kernel's.

## Tasks (Kernel Data Group)

- Some functions take the kernel data group's locks themselves:
  - `vTaskInternalSetTimeOutState()` and `xTaskRemoveFromEventList()`, because they are called from critical sections of other data groups
  - `xTaskIncrementTick()` and `vTaskSwitchContext()`, because the port calls them without a kernel lock held
- `eTaskConfirmSleepModeStatus()` takes only the kernel ISR lock and keeps the interrupt mask of its caller. It relies on the scheduler suspension of the calling core, which holds the kernel task lock.
- `xTaskPriorityDisinherit()` takes the kernel critical section only when the holder's priority is inherited, so it takes no kernel lock when the holder has not inherited a priority.
- Some functions are called while another data group is locked, so they suspend the kernel data group themselves:
  - `vTaskPlaceOnEventList()`
  - `vTaskPlaceOnUnorderedEventList()`
- `vTaskPlaceOnEventListRestricted()` is called while the timer queue is locked, with the scheduler suspended by its caller, `vQueueWaitForMessageRestrictedFromTime()`.
- `vTaskSuspendAll()` takes the kernel data group's `xTaskSpinlock` and holds it until `xTaskResumeAll()`, and records the core that suspended the scheduler (see *Scheduler Suspension*).
- `pvTaskIncrementMutexHeldCount()` and `xTaskPriorityDisinherit()` change the held count of the calling task without the kernel critical section. Only the holding task writes it, with the task lock of the mutex's queue held, so `vTaskPriorityDisinheritAfterTimeout()` for the same mutex on another core runs before or after the whole give. A timeout on another mutex of the holder can read the count before or after it changes. If it still counts the mutex that is being given, the holder keeps its inherited priority until it gives its last mutex, as it does when the timeout comes before the give.

## Queue

- Added `queueLOCK()` and `queueUNLOCK()`
  - If granular locks are disabled, reverts to the previous `prvLockQueue()` and `prvUnlockQueue()`
  - If granular locks are enabled, will lock/unlock the queue data group for tasks

## Event Groups

- Added `event_groupsLOCK()` and `event_groupsUNLOCK()`
  - If granular locks are disabled, reverts to the previous `vTaskSuspendAll()` and `xTaskResumeAll()` calls
  - If granular locks are enabled, will lock/unlock the event groups data group for tasks
- `xEventGroupSetBits()` and `vEventGroupDelete()` will manually walk the task lists (which belong to the kernel data group). Thus, an extra `vTaskSuspendAll()`/`xTaskResumeAll()` is added to ensure that the kernel data group is suspended while walking those tasks lists.
  - `xEventGroupSetBits()` suspends the kernel data group only when `xTasksWaitingForBits` is not empty. Tasks are added to that list only while the event group is locked (`xEventGroupWaitBits()` and `xEventGroupSync()`), and `xEventGroupSetBits()` holds the same lock, so a list that is empty when it is checked stays empty for the rest of the call and there is nothing to walk. Removal by the tick, `vTaskDelete()`, `vTaskSuspend()` or `xTaskAbortDelay()` can only shorten the list.

## Stream Buffer

- Added `sbLOCK()` and `sbUNLOCK()`
  - If granular locks are disabled, reverts to the previous `vTaskSuspendAll()` and `xTaskResumeAll()` calls
  - If granular locks are enabled, will lock/unlock the stream buffer data group for tasks
- A task that has waited on a stream buffer clears `xTaskWaitingToSend` or `xTaskWaitingToReceive` in the critical section of the stream buffer. Another core checks the handle and then uses it to notify the task, so without the critical section the handle can become NULL in between.

## Timers

- Timers don't have a lock/unlock function. Without granular locks, the timer task suspends the scheduler to freeze the tick count from its read of the time until it blocks.
- With granular locks, the timer task reads the time with the scheduler running, and blocks with `vQueueWaitForMessageRestrictedFromTime()` (see *Scheduler Suspension*). A tick count overflow since the time was read means that the wait for the next timer has passed, so the task does not block for it, and the next read of the time switches the timer lists.

# Changes Needed by Granular Locks

## Priority Inheritance

`xQueueSemaphoreTake()` enters a kernel critical section around `xTaskPriorityInherit()`, as before. When a take that raised the holder's priority times out, it enters a kernel critical section inside the critical section of the mutex's queue while it reads the highest priority of the waiting tasks and calls `vTaskPriorityDisinheritAfterTimeout()`, as both access the kernel data group.

## Nested Calls of `vTaskPreemptionEnable()`

A task can hold the locks of more than one data group, and each lock disables preemption. With granular locks `uxPreemptionDisable` is therefore a count, and the task can be preempted only when the count is zero.

# TCB Locks

When `portUSING_GRANULAR_LOCKS == 1` and `configNUMBER_OF_CORES > 1`, each TCB carries an additional spinlock (`xTCBSpinlock`) that guards TCB-specific fields touched by preemption-disable / preemption-enable paths (`uxPreemptionDisable`, `uxDeferredStateChange`). The TCB lock is acquired via `vTaskTCBEnterCritical()` / `vTaskTCBExitCritical()` and is taken after the kernel ISR spinlock when a core needs both. Using a per-TCB lock here avoids contention on the kernel data-group lock for the common case where a task only needs to inspect or update its own preemption-disable state.

To change the preemption count of another task, a core takes the kernel ISR spinlock and then the TCB lock of that task. A task that blocks reads its count twice in one kernel critical section, once to decide that it yields and once in the exit of the section, and the kernel ISR spinlock keeps the count from changing in between.

A task with preemption enabled that enters its outermost critical section, or suspends the scheduler, first takes a yield that was requested of it.

A task must disable its own preemption. Another task may disable it only while the task cannot run on another core, and the kernel does not check this. A task that blocks, or that another core suspends or deletes, first leaves the ready list and is switched out afterwards. If another core disables the preemption of the task in between, the task keeps running although it has blocked or was suspended or deleted. If the task was also asked to yield, it can wait at the entry of its next critical section until its preemption is enabled again. A task that was just suspended can still run until its core takes the yield interrupt. Handling this case in the kernel would add work to every context switch.

# Deferred State Changes

Calls that change a task's run state (`vTaskDelete()`, `vTaskSuspend()`) cannot run their full effect while the target task has preemption disabled, because the target task would then be switched out although it has disabled its preemption. Granular locks introduce `uxDeferredStateChange` on the TCB to record the requested transition (`tskDEFERRED_DELETION`, `tskDEFERRED_SUSPENSION`). The deferred work is then performed at the next `xTaskPreemptionEnableWithYieldStatus()` once the preemption-disable count drops to zero, outside the TCB critical section so that any context switch and the post-state-change ready-list manipulation happen in a regular kernel critical section. Only a task that runs on its core can be inside a data group section, because the kernel never blocks inside one, so a request is deferred only while the target runs and has not blocked. A task that blocks with preemption disabled carries out a request deferred earlier before it is switched out, and a request for a blocked task takes effect at once.

# ISR-Only Kernel Critical Section Helpers

`prvKernelEnterISROnlyCritical()` / `prvKernelExitISROnlyCritical()` are internal helpers used to enter the kernel data group from a context that is already inside a surrounding data-group critical section (and therefore already has interrupts disabled and holds the surrounding data group's ISR spinlock). Unlike `kernelENTER_CRITICAL_FROM_ISR()` / `kernelEXIT_CRITICAL_FROM_ISR()`, they do not touch the interrupt state — the outer section owns that — and they only acquire/release the kernel ISR spinlock and adjust the per-core kernel critical-nesting count. `xTaskRemoveFromEventList()` uses these helpers so that callers walking an event list while holding e.g. a queue's spinlock do not need to know whether they are in task or ISR context. `xTaskGenericNotifyStateClear()` also takes only the kernel ISR spinlock, as every writer of the notification state holds it, so that a stream buffer that clears its waiting task's notification state does not take the kernel task spinlock inside its own critical section.

# Event-List Check and Removal Races

Under granular locks, a queue's event lists (`xTasksWaitingToSend`, `xTasksWaitingToReceive`, and the waiting list of a queue set container) are changed under two locks. A task adds itself to an event list while it holds the queue's task spinlock, with the queue locked. Every removal holds the kernel ISR spinlock. Interrupts do not add to event lists.

A queue checks an event list with `listLIST_IS_EMPTY()` before it calls `xTaskRemoveFromEventList()`, which takes the kernel ISR spinlock. Each check is made while the queue holds a lock that excludes additions, so the list can only shrink while the check is in effect.

- Task functions check inside the queue critical section, which holds the queue's task spinlock.
- `FromISR` functions and the queue set notification check while they hold the queue's ISR spinlock and the queue is unlocked.
- `prvUnlockQueue()` checks while its caller still holds the queue's task spinlock from `queueLOCK()`.

An empty list therefore stays empty, and skipping the call gives the same result as the call. A list that was not empty can be emptied by a removal on another core, for example a timeout in the tick, so the remove functions check the list again under the kernel ISR spinlock.

Every removal that makes the task ready and is made without the lock of the object requests the yields for the task before it removes the event list item, in the same kernel ISR critical section. A core that finds the list empty therefore also finds any yield requested for its core.

# Behaviour Changes

Application code can notice the following changes. The lock order check for code that runs while the scheduler is suspended is described in *Scheduler Suspension*.

## Builds Without Granular Locks

With `portUSING_GRANULAR_LOCKS == 0` the kernel matches the upstream kernel except for these changes:

- The task control block member of preemption disable is `uxPreemptionDisable`, a `UBaseType_t` that is 0 or 1, in place of `xPreemptionDisable`; `StaticTask_t` keeps its size.
- `xTaskRemoveFromEventList()` keeps its body in a static function.
- `vTaskDelete()` finds the core of the deleted task with `prvGetExecutingCore()` for the delete hook, and `vTaskDelete()` and `vTaskSuspend()` hold the deferral variables of granular locks, which are constant there.
- `vTaskCoreAffinitySet()` passes the task control block, not the task handle, to the kernel's yield request, because the handle can be NULL.
- `xTaskResumeAll()` does not call `portRELEASE_TASK_LOCK()` in a single-core build, where `vTaskSuspendAll()` does not take the lock.
- A task that has waited on a stream buffer clears its handle in a critical section (see *Stream Buffer*).

## Nested Preemption Disable

This applies only with granular locks. Without them, `vTaskPreemptionDisable()` sets a flag in the task, and `vTaskPreemptionEnable()` clears it and always asks the task's core to yield, as before. With granular locks the flag is a count (`uxPreemptionDisable`):

- `vTaskPreemptionDisable()` adds one and `vTaskPreemptionEnable()` subtracts one, so the calls can be nested. Preemption is enabled again only when the count reaches zero. A `vTaskPreemptionEnable()` call without a matching disable is not allowed, and `configASSERT()` reports it.
- While the count is above zero, a yield requested for the task's core is recorded and not sent, and `vTaskSwitchContext()` records the yield in the same way. When the count reaches zero, the core yields only if a yield was recorded meanwhile.
- Before the scheduler starts, both functions do nothing. A `vTaskPreemptionDisable()` call made before the start is not counted, so it must not be paired with a `vTaskPreemptionEnable()` call after the start. Let the task disable its preemption when it starts to run instead.
- Application code must not call either function while the calling task has suspended the scheduler. Call them before `vTaskSuspendAll()` or after `xTaskResumeAll()`.

With granular locks, code that calls `vTaskPreemptionDisable()` more than once needs the same number of `vTaskPreemptionEnable()` calls. With granular locks, code that relied on a yield from every `vTaskPreemptionEnable()` no longer gets one. With granular locks, `vTaskSuspend()` and `vTaskDelete()` of a running task with preemption disabled take effect when the task enables preemption again or blocks (*Deferred State Changes*). This includes a call by the task itself: `vTaskSuspend( NULL )` and `vTaskDelete( NULL )` return when the caller has preemption disabled, and the caller is suspended or deleted when it enables preemption.

## Tick Hook Outside the Kernel Critical Section

With granular locks, `xTaskIncrementTick()` calls `vApplicationTickHook()` after it has left the kernel critical section, because queue functions called from the hook take the queue's locks, which must not be taken inside the kernel data group. A yield that the hook requests for the tick's core is read after the hook, so a task that the hook makes ready still runs at the end of the tick interrupt. Without granular locks the hook runs inside `xTaskIncrementTick()` as before.

# Known Limitations

- Under `configRUN_MULTIPLE_PRIORITIES == 1`, the relaxed lock hierarchy means that an unblock triggered by a tick on one core may take effect on the unblocking core a little later than under global locking.
- With granular locks and `configRUN_MULTIPLE_PRIORITIES == 0`, a task with preemption disabled is not switched out when a higher priority task becomes ready, so while preemption is disabled tasks of different priorities can run at the same time. The yield is taken when the task enables preemption again. Every data group lock and critical section disables preemption, and these sections in the kernel's own functions are short. Without granular locks, `FreeRTOS.h` rejects task preemption disable with `configRUN_MULTIPLE_PRIORITIES == 0`, as before.
- A core whose task holds a data group lock or is in a data group critical section is not asked to run a task that the section readies, because preemption is disabled. Another core with a task of lower priority than the readied task is asked instead. If the core affinity of the task that is switched out does not allow another core, that task waits although the first core runs a task of lower priority.
- Only the ESP-IDF ports for Xtensa and RISC-V support granular locks. Other SMP ports must provide the spinlock and critical nesting macros listed in *Porting Interface* before they can enable granular locks.
