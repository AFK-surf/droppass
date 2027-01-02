cmake_minimum_required(VERSION 3.22.1)
project(droppass_invar_android C)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)

if(NOT INVAR_DIR)
    message(FATAL_ERROR "INVAR_DIR must point to pinned invar@d3cf3d58 checkout")
endif()
if(NOT DROPPASS_MOBILE_LIB)
    message(FATAL_ERROR "DROPPASS_MOBILE_LIB must point to libdroppass_mobile_native.a")
endif()
if(NOT PION_RT_OBJ)
    message(FATAL_ERROR "PION_RT_OBJ must point to pion_rt.o built for android_arm64")
endif()

set(PION_EXTRA_OBJS "")
if(PION_RT_IO_OBJ)
    list(APPEND PION_EXTRA_OBJS "${PION_RT_IO_OBJ}")
endif()
if(PION_RT_MATH_OBJ)
    list(APPEND PION_EXTRA_OBJS "${PION_RT_MATH_OBJ}")
endif()
if(PION_RT_BUDGET_OBJ)
    list(APPEND PION_EXTRA_OBJS "${PION_RT_BUDGET_OBJ}")
endif()

# pionc build --target android_arm64 --entry-symbol invar_main --emit-staticlib
# already compiles and bundles Invar's android_host.c, film_none.c,
# pion_mb_compat.c, and wake_bridge.c inside libdroppass_mobile_native.a.
# Wrap it in --whole-archive so JNI_OnLoad and Java_dev_invar_* exports are kept.
add_library(invar_android SHARED
    "${CMAKE_CURRENT_SOURCE_DIR}/droppass_android_bridge.c"
    "${PION_RT_OBJ}"
    ${PION_EXTRA_OBJS}
)

target_include_directories(invar_android PRIVATE
    "${INVAR_DIR}/packages/host/compat"
    "${INVAR_DIR}/packages/host/native"
)

target_compile_options(invar_android PRIVATE
    -O2
    -ffp-contract=off
    -Wall
    -Wextra
    -Wno-unused-parameter
    -Wno-unused-function
)

target_link_options(invar_android PRIVATE
    -Wl,-Bsymbolic
    -Wl,--no-undefined
    -Wl,-z,max-page-size=16384
)

target_link_libraries(invar_android
    "-Wl,--whole-archive"
    "${DROPPASS_MOBILE_LIB}"
    "-Wl,--no-whole-archive"
    GLESv3
    EGL
    android
    log
    z
    m
)
