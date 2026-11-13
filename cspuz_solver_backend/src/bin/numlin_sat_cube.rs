fn main() {
    std::process::exit(cspuz_solver_backend::numlin_cube::run(std::env::args().skip(1)).code);
}
