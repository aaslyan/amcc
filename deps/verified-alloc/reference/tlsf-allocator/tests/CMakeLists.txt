# Extensive tests
add_executable(test_tlsf_extensive test_tlsf_extensive.cpp)
target_link_libraries(test_tlsf_extensive PRIVATE tlsf)

add_executable(test_pool_extensive test_pool_extensive.cpp)
target_link_libraries(test_pool_extensive PRIVATE tlsf)

add_executable(test_stl_extensive test_stl_extensive.cpp)
target_link_libraries(test_stl_extensive PRIVATE tlsf)

# Benchmarks
add_executable(benchmark benchmark.cpp)
target_link_libraries(benchmark PRIVATE tlsf)

add_executable(benchmark_comprehensive benchmark_comprehensive.cpp)
target_link_libraries(benchmark_comprehensive PRIVATE tlsf)

add_executable(benchmark_latency benchmark_latency.cpp)
target_link_libraries(benchmark_latency PRIVATE tlsf)

add_executable(benchmark_pool benchmark_pool.cpp)
target_link_libraries(benchmark_pool PRIVATE tlsf)

# Register tests with CTest
add_test(NAME test_tlsf_extensive COMMAND test_tlsf_extensive)
add_test(NAME test_pool_extensive COMMAND test_pool_extensive)
add_test(NAME test_stl_extensive COMMAND test_stl_extensive)
