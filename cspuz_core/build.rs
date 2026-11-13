use std::env;
use std::fs;

fn cpp17_build() -> cc::Build {
    let mut ret = cc::Build::new();

    if ret.get_compiler().is_like_msvc() {
        ret.flag("/std:c++17");
    } else {
        ret.flag("-std=c++17");
    }

    if env::var("TARGET").unwrap().ends_with("windows-gnu") {
        // cc 1.2 emits a dynamic stdc++ dependency by default. Select the archive
        // explicitly so downstream Rust executables do not need a MinGW DLL.
        ret.cpp_link_stdlib(None);
    }
    ret
}

fn build_glucose() {
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();

    let build_target = vec![
        "lib/glucose_extensions/core/Solver.cc",
        "lib/glucose/utils/Options.cc",
        "lib/glucose/constraints/Graph.cc",
        "lib/glucose/constraints/OrderEncodingLinear.cc",
        "lib/glucose/constraints/GraphDivision.cc",
    ];

    #[cfg(feature = "csp-extra-constraints")]
    let build_target = build_target
        .into_iter()
        .chain(["lib/glucose/constraints/DirectEncodingExtension.cc"])
        .collect::<Vec<_>>();

    #[cfg(not(feature = "csp-extra-constraints"))]
    let puzzle_solver_minimal_flag = "-DPUZZLE_SOLVER_MINIMAL=1";
    #[cfg(feature = "csp-extra-constraints")]
    let puzzle_solver_minimal_flag = "-DPUZZLE_SOLVER_MINIMAL=0";

    if arch == "wasm32" {
        // TODO: cspuz_core can be built for wasm32-unknown-emscripten target, but the produced
        // library is hard to use (only a .wasm file is generated without any glue .js files).
        cpp17_build()
            .cpp(true)
            .file("lib/glucose_bridge.cpp")
            .files(&build_target)
            .include("lib/glucose_extensions")
            .include("lib/glucose")
            .flag("-DGLUCOSE_FIX_OPTIONS")
            .flag("-DGLUCOSE_UNUSE_STDIO")
            .flag(puzzle_solver_minimal_flag)
            .warnings(false)
            .compile("calc");
    } else {
        cpp17_build()
            .cpp(true)
            .file("lib/glucose_bridge.cpp")
            .files(&build_target)
            .include("lib/glucose_extensions")
            .include("lib/glucose")
            .flag(puzzle_solver_minimal_flag)
            .warnings(false)
            .compile("calc");
    }
    println!("cargo:rerun-if-changed=lib/glucose_bridge.cpp");
    println!("cargo:rerun-if-changed=lib/glucose_bridge.h");
    println!("cargo:rerun-if-changed=lib/glucose_extensions/core/Solver.cc");
    println!("cargo:rerun-if-changed=lib/glucose_extensions/core/Solver.h");
    println!("cargo:rerun-if-changed=lib/glucose_extensions/core/SolverTypes.h");
}

fn build_cadical() {
    let mut build_target = vec![];
    for name in fs::read_dir("lib/cadical/src").unwrap() {
        let name = name.unwrap();
        let name = name.path().to_str().map(|x| x.to_owned()).unwrap();
        if name.ends_with(".cpp")
            && !name.ends_with("/cadical.cpp")
            && !name.ends_with("/mobical.cpp")
        {
            build_target.push(name.to_owned());
        }
    }

    cpp17_build()
        .cpp(true)
        .file("lib/cadical_bridge.cpp")
        .files(&build_target)
        .include("lib/cadical/src")
        .flag("-DVERSION=\"1.5.3\"") // TODO
        .flag("-DNBUILD")
        .warnings(false)
        .compile("cadical");

    println!("cargo:rerun-if-changed=lib/cadical_bridge.cpp");
}

fn main() {
    build_glucose();

    if env::var("CARGO_FEATURE_BACKEND_CADICAL").is_ok() {
        build_cadical();
    }
    if env::var("TARGET").unwrap().ends_with("windows-gnu") {
        let archive = cc::Build::new()
            .cpp(true)
            .get_compiler()
            .to_command()
            .arg("-print-file-name=libstdc++.a")
            .output()
            .expect("locate MinGW static C++ runtime");
        assert!(archive.status.success(), "locate MinGW static C++ runtime");
        let archive = String::from_utf8(archive.stdout).unwrap();
        let archive = std::path::Path::new(archive.trim());
        assert!(archive.is_absolute() && archive.is_file(), "MinGW libstdc++.a not found");
        println!("cargo:rustc-link-search=native={}", archive.parent().unwrap().display());
        println!("cargo:rustc-link-lib=static=stdc++");
    }
}
