cmake_minimum_required(VERSION 3.14)
project(tlsf-allocator
    VERSION 1.0.0
    DESCRIPTION "High-performance TLSF memory allocator library"
    LANGUAGES CXX
)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

# Options
option(TLSF_BUILD_TESTS "Build tests" ON)
option(TLSF_BUILD_EXAMPLES "Build examples" ON)
option(TLSF_DEBUG "Enable debug assertions and output" OFF)

# Header-only library
add_library(tlsf INTERFACE)
add_library(tlsf::tlsf ALIAS tlsf)

target_include_directories(tlsf INTERFACE
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
    $<INSTALL_INTERFACE:include>
)

target_compile_features(tlsf INTERFACE cxx_std_17)

if(TLSF_DEBUG)
    target_compile_definitions(tlsf INTERFACE TLSF_DEBUG)
endif()

# Tests
if(TLSF_BUILD_TESTS)
    enable_testing()
    add_subdirectory(tests)
endif()

# Examples
if(TLSF_BUILD_EXAMPLES)
    add_subdirectory(examples)
endif()

# Installation
include(GNUInstallDirs)
include(CMakePackageConfigHelpers)

install(TARGETS tlsf
    EXPORT tlsfTargets
    INCLUDES DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}
)

install(DIRECTORY include/tlsf
    DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}
)

install(EXPORT tlsfTargets
    FILE tlsfTargets.cmake
    NAMESPACE tlsf::
    DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/tlsf
)

configure_package_config_file(
    ${CMAKE_CURRENT_SOURCE_DIR}/cmake/tlsfConfig.cmake.in
    ${CMAKE_CURRENT_BINARY_DIR}/tlsfConfig.cmake
    INSTALL_DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/tlsf
)

write_basic_package_version_file(
    ${CMAKE_CURRENT_BINARY_DIR}/tlsfConfigVersion.cmake
    VERSION ${PROJECT_VERSION}
    COMPATIBILITY SameMajorVersion
)

install(FILES
    ${CMAKE_CURRENT_BINARY_DIR}/tlsfConfig.cmake
    ${CMAKE_CURRENT_BINARY_DIR}/tlsfConfigVersion.cmake
    DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/tlsf
)
