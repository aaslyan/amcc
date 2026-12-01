cmake_minimum_required(VERSION 3.14)
project(verified-alloc C CXX)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_C_EXTENSIONS OFF)

if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()

option(VA_SANITIZE "Build with AddressSanitizer + UndefinedBehaviorSanitizer" OFF)
set(VA_SANITIZERS "address,undefined" CACHE STRING "sanitizer list used when VA_SANITIZE is ON")
option(VA_WERROR "-Wall -Wextra -Werror on our own code (alloc.h, compat/, tests/smoke.c)" ON)

enable_testing()

set(REF_DIR ${CMAKE_SOURCE_DIR}/reference/tlsf-allocator)

set(SAN_FLAGS "")
if(VA_SANITIZE)
  set(SAN_FLAGS -fsanitize=${VA_SANITIZERS} -fno-sanitize-recover=all -fno-omit-frame-pointer)
endif()

set(OWN_WARN "")
if(VA_WERROR)
  set(OWN_WARN -Wall -Wextra -Werror)
endif()

# --- C smoke test (our code: warnings are errors) ---
add_executable(smoke tests/smoke.c)
target_include_directories(smoke PRIVATE ${CMAKE_SOURCE_DIR})
target_compile_options(smoke PRIVATE ${OWN_WARN} ${SAN_FLAGS})
target_link_options(smoke PRIVATE ${SAN_FLAGS})
add_test(NAME smoke COMMAND smoke)

# --- alloc.h and compat/ headers as C++ with -Werror ---
add_executable(compat_headers tests/compat_headers.cpp)
target_include_directories(compat_headers PRIVATE ${CMAKE_SOURCE_DIR}/compat)
target_compile_options(compat_headers PRIVATE ${OWN_WARN} ${SAN_FLAGS})
target_link_options(compat_headers PRIVATE ${SAN_FLAGS})
add_test(NAME compat_headers COMMAND compat_headers)

# --- The reference tests and benchmarks, unchanged, in two flavours ---
set(REF_TESTS test_tlsf_extensive test_pool_extensive test_stl_extensive)
set(REF_BENCHES benchmark benchmark_comprehensive benchmark_latency benchmark_pool)

# flavour name -> include directory
set(FLAVOURS orig compat)
set(INC_orig ${REF_DIR}/include)
set(INC_compat ${CMAKE_SOURCE_DIR}/compat)

foreach(flavour ${FLAVOURS})
  foreach(t ${REF_TESTS} ${REF_BENCHES})
    set(tgt ${t}_${flavour})
    add_executable(${tgt} ${REF_DIR}/tests/${t}.cpp)
    # tests include "test_common.hpp" from their own directory (found by quote include)
    target_include_directories(${tgt} PRIVATE ${INC_${flavour}})
    # Reference sources are not held to -Werror; plain -Wall -Wextra to see warnings.
    target_compile_options(${tgt} PRIVATE -Wall -Wextra ${SAN_FLAGS})
    target_link_options(${tgt} PRIVATE ${SAN_FLAGS})
  endforeach()
  foreach(t ${REF_TESTS})
    add_test(NAME ${t}_${flavour} COMMAND ${t}_${flavour})
  endforeach()
  # Benchmarks run briefly as a build/run check; labelled so ctest -LE bench skips them.
  foreach(t ${REF_BENCHES})
    add_test(NAME ${t}_${flavour} COMMAND ${t}_${flavour})
    set_tests_properties(${t}_${flavour} PROPERTIES LABELS bench TIMEOUT 600)
  endforeach()
endforeach()

# --- Our benchmark (bench/): alloc.h vs the original C++ vs malloc ---
add_executable(bench_alloc_orig bench/bench_alloc.cpp)
target_include_directories(bench_alloc_orig PRIVATE ${INC_orig})
target_compile_definitions(bench_alloc_orig PRIVATE BENCH_FLAVOUR="orig")
target_compile_options(bench_alloc_orig PRIVATE -Wall -Wextra ${SAN_FLAGS})
target_link_options(bench_alloc_orig PRIVATE ${SAN_FLAGS})
add_executable(bench_alloc_compat bench/bench_alloc.cpp)
target_include_directories(bench_alloc_compat PRIVATE ${INC_compat})
target_compile_definitions(bench_alloc_compat PRIVATE BENCH_FLAVOUR="compat" BENCH_HAVE_C)
target_compile_options(bench_alloc_compat PRIVATE ${OWN_WARN} ${SAN_FLAGS})
target_link_options(bench_alloc_compat PRIVATE ${SAN_FLAGS})
foreach(tgt bench_alloc_orig bench_alloc_compat)
  add_test(NAME ${tgt} COMMAND ${tgt} 1)
  set_tests_properties(${tgt} PROPERTIES LABELS bench TIMEOUT 600)
endforeach()

# --- Phase 4: stress and fault injection (our code: warnings are errors) ---
foreach(t stress fault)
  add_executable(${t} tests/${t}.c)
  target_compile_options(${t} PRIVATE ${OWN_WARN} ${SAN_FLAGS})
  target_link_options(${t} PRIVATE ${SAN_FLAGS})
endforeach()
add_test(NAME stress COMMAND stress 200000 1)
add_test(NAME stress_seed2 COMMAND stress 200000 2)
add_test(NAME fault COMMAND fault 4)
set_tests_properties(stress stress_seed2 fault PROPERTIES LABELS stress TIMEOUT 1800)
