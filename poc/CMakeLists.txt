# SPDX-FileCopyrightText: 2026 Isak Ruas
# SPDX-License-Identifier: AGPL-3.0-only
cmake_minimum_required(VERSION 3.25)
project(pqsm LANGUAGES CXX)
if(WIN32)
  enable_language(RC)
endif()

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

set(BORINGSSL_ROOT "$ENV{BORINGSSL_ROOT}" CACHE PATH "BoringSSL install prefix (include/, lib/libcrypto.a)")
set(BORINGSSL_SRC "$ENV{BORINGSSL_SRC}" CACHE PATH "BoringSSL source tree (for the internal deterministic ML-DSA entry point)")
option(PQSM_SANITIZE "Build with -fsanitize=address,undefined" OFF)
option(PQSM_FUZZ "Build the libFuzzer target (clang only)" OFF)
option(PQSM_STATIC "Link the programs statically (Linux with musl: programs that run on any distribution)" OFF)
option(PQSM_PORTABLE_POSIX "On Linux, use the portable POSIX calls of macOS instead of the Linux ones (to test them)" OFF)

if(NOT EXISTS "${BORINGSSL_ROOT}/lib/libcrypto.a")
  message(FATAL_ERROR "BoringSSL not found: set BORINGSSL_ROOT (use the Docker image, see README)")
endif()

add_library(boringssl_crypto STATIC IMPORTED)
set_target_properties(boringssl_crypto PROPERTIES
  IMPORTED_LOCATION "${BORINGSSL_ROOT}/lib/libcrypto.a"
  INTERFACE_INCLUDE_DIRECTORIES "${BORINGSSL_ROOT}/include"
  # -I, not -isystem: BoringSSL's headers come before any other OpenSSL
  # headers of the system (Homebrew's in /usr/local/include, CPATH).
  SYSTEM FALSE)
find_package(Threads REQUIRED)

# The operating system layer (include/pqsm/os.hpp).
if(WIN32)
  set(PQSM_OS_SOURCE src/os_windows.cpp)
  # Static programs: nothing to install beside the .exe files.
  set(CMAKE_EXE_LINKER_FLAGS "${CMAKE_EXE_LINKER_FLAGS} -static")
else()
  set(PQSM_OS_SOURCE src/os_posix.cpp)
  if(PQSM_STATIC)
    set(CMAKE_EXE_LINKER_FLAGS "${CMAKE_EXE_LINKER_FLAGS} -static")
  endif()
endif()

set(PQSM_WARNINGS -Wall -Wextra -Wpedantic -Werror)
set(PQSM_SAN_FLAGS)
if(PQSM_FUZZ)
  set(PQSM_SAN_FLAGS -fsanitize=fuzzer-no-link,address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
elseif(PQSM_SANITIZE)
  set(PQSM_SAN_FLAGS -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
endif()

function(pqsm_target t)
  target_compile_options(${t} PRIVATE ${PQSM_WARNINGS} ${PQSM_SAN_FLAGS})
  target_link_options(${t} PRIVATE ${PQSM_SAN_FLAGS})
  # Windows programs run with UTF-8 as their code page (arguments, paths).
  get_target_property(type ${t} TYPE)
  if(WIN32 AND type STREQUAL "EXECUTABLE")
    target_sources(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/apps/windows/pqsm.rc)
  endif()
endfunction()

add_library(pqsm STATIC src/crypto.cpp src/wire.cpp src/retirement.cpp src/node.cpp src/node_state.cpp src/relay.cpp src/relay_store.cpp src/storage.cpp src/agent.cpp src/config.cpp src/transport.cpp
  src/net.cpp src/det_sign.cpp ${PQSM_OS_SOURCE})
target_include_directories(pqsm PUBLIC include PRIVATE src)
target_link_libraries(pqsm PUBLIC boringssl_crypto Threads::Threads)
if(WIN32)
  target_compile_definitions(pqsm PUBLIC _WIN32_WINNT=0x0A00 WINVER=0x0A00)
  target_link_libraries(pqsm PUBLIC ws2_32 advapi32)
endif()
if(PQSM_PORTABLE_POSIX)
  target_compile_definitions(pqsm PRIVATE PQSM_PORTABLE_POSIX)
endif()
# The internal BoringSSL header is only needed by det_sign.cpp.
set_source_files_properties(src/det_sign.cpp PROPERTIES COMPILE_OPTIONS "-isystem;${BORINGSSL_SRC}")
pqsm_target(pqsm)

# Programs.
add_executable(pqsm-node apps/pqsm_node.cpp)
target_link_libraries(pqsm-node PRIVATE pqsm)
pqsm_target(pqsm-node)
add_executable(pqsm-relay apps/pqsm_relay.cpp)
target_link_libraries(pqsm-relay PRIVATE pqsm)
pqsm_target(pqsm-relay)
install(TARGETS pqsm-node pqsm-relay RUNTIME DESTINATION bin)
install(FILES examples/pqsm-node.conf examples/pqsm-relay.conf DESTINATION share/pqsm/examples)

# Demos and tools.
add_executable(pqsm_demo demo/inproc_demo.cpp)
target_link_libraries(pqsm_demo PRIVATE pqsm)
pqsm_target(pqsm_demo)

add_library(pqsm_vectors STATIC tools/vectors.cpp)
target_include_directories(pqsm_vectors PUBLIC tools)
target_link_libraries(pqsm_vectors PUBLIC pqsm)
pqsm_target(pqsm_vectors)

add_executable(pqsm_test_attacker tools/test_attacker.cpp)
target_link_libraries(pqsm_test_attacker PRIVATE pqsm)
pqsm_target(pqsm_test_attacker)

add_executable(pqsm_test_signal tools/test_signal.cpp)
target_link_libraries(pqsm_test_signal PRIVATE pqsm)
pqsm_target(pqsm_test_signal)

add_executable(pqsm_gen_vectors tools/gen_vectors.cpp)
target_link_libraries(pqsm_gen_vectors PRIVATE pqsm_vectors)
pqsm_target(pqsm_gen_vectors)

# Tests.
enable_testing()
foreach(t test_kat test_wire test_node test_retirement test_security test_transport test_vectors
          test_storage test_persistence test_timers test_limits test_retrieval test_agent test_config)
  add_executable(${t} tests/${t}.cpp)
  target_include_directories(${t} PRIVATE tests)
  target_link_libraries(${t} PRIVATE pqsm_vectors)  # (which brings pqsm)
  pqsm_target(${t})
  add_test(NAME ${t} COMMAND ${t})
endforeach()
set_tests_properties(test_vectors PROPERTIES ENVIRONMENT "PQSM_VECTORS_FILE=${CMAKE_CURRENT_SOURCE_DIR}/test-vectors.json")
set_tests_properties(test_config PROPERTIES ENVIRONMENT "PQSM_EXAMPLES_DIR=${CMAKE_CURRENT_SOURCE_DIR}/examples")
add_test(NAME demo_inproc COMMAND pqsm_demo)
# End to end: real daemons as processes (a POSIX shell; on Windows the one of Git).
find_program(PQSM_SH sh REQUIRED)
foreach(s tcp udp restart rotation revocation exposure relays limit)
  add_test(NAME e2e_${s} COMMAND ${PQSM_SH} ${CMAKE_CURRENT_SOURCE_DIR}/tests/e2e/e2e.sh ${s} ${CMAKE_CURRENT_BINARY_DIR})
  set_tests_properties(e2e_${s} PROPERTIES TIMEOUT 600)
endforeach()

if(PQSM_FUZZ)
  add_executable(fuzz_receive fuzz/fuzz_receive.cpp)
  target_link_libraries(fuzz_receive PRIVATE pqsm_vectors)
  target_compile_options(fuzz_receive PRIVATE ${PQSM_WARNINGS} -fsanitize=fuzzer,address,undefined)
  target_link_options(fuzz_receive PRIVATE -fsanitize=fuzzer,address,undefined)
endif()
