# FreeRTOS internal cmake file. Do not use it in user top-level project

add_library(${FREERTOS_TARGET_PREFIX}freertos_kernel_include INTERFACE)

target_include_directories(${FREERTOS_TARGET_PREFIX}freertos_kernel_include
    INTERFACE
        .
        # Note: DEPRECATED but still supported, may be removed in a future release.
        $<$<NOT:$<TARGET_EXISTS:${FREERTOS_TARGET_PREFIX}freertos_config>>:${FREERTOS_CONFIG_FILE_DIRECTORY}>
)

target_link_libraries(${FREERTOS_TARGET_PREFIX}freertos_kernel_include
    INTERFACE
        $<$<TARGET_EXISTS:${FREERTOS_TARGET_PREFIX}freertos_config>:${FREERTOS_TARGET_PREFIX}freertos_config>
)
