// Kernel n-body in Rust: the same steps as main.vet, line for line. run.rs builds and compares
// them, with and without overflow checks.

struct Body {
    x: f64,
    y: f64,
    z: f64,
    vx: f64,
    vy: f64,
    vz: f64,
    mass: f64,
}

fn solar_mass() -> f64 {
    4.0 * 3.141592653589793 * 3.141592653589793
}

// Takes the speed for one day and the mass in Suns.
fn planet(x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, mass: f64) -> Body {
    let days = 365.24;
    Body { x, y, z, vx: vx * days, vy: vy * days, vz: vz * days, mass: mass * solar_mass() }
}

fn sun_and_planets() -> [Body; 5] {
    [
        planet(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0),
        planet(4.841431442464721, -1.1603200440274284, -0.10362204447112311, 0.001660076642744037, 0.007699011184197404, -0.0000690460016972063, 0.0009547919384243266),
        planet(8.34336671824458, 4.124798564124305, -0.4035234171143214, -0.002767425107268624, 0.004998528012349172, 0.000023041729757376393, 0.0002858859806661308),
        planet(12.894369562139131, -15.111151401698631, -0.22330757889265573, 0.002964601375647616, 0.0023784717395948095, -0.000029658956854023756, 0.00004366244043351563),
        planet(15.379697114850917, -25.919314609987964, 0.17925877295037118, 0.0026806777249038932, 0.001628241700382423, -0.00009515922545197159, 0.000051513890204661145),
    ]
}

// Gives the Sun a speed that makes the total momentum zero.
fn offset_momentum(bodies: &mut [Body; 5]) {
    let (mut px, mut py, mut pz) = (0.0, 0.0, 0.0);
    for i in 0..bodies.len() {
        px = px + bodies[i].vx * bodies[i].mass;
        py = py + bodies[i].vy * bodies[i].mass;
        pz = pz + bodies[i].vz * bodies[i].mass;
    }
    bodies[0].vx = -px / solar_mass();
    bodies[0].vy = -py / solar_mass();
    bodies[0].vz = -pz / solar_mass();
}

fn energy(bodies: &[Body; 5]) -> f64 {
    let mut e = 0.0;
    for i in 0..bodies.len() {
        let speed = bodies[i].vx * bodies[i].vx + bodies[i].vy * bodies[i].vy + bodies[i].vz * bodies[i].vz;
        e = e + 0.5 * bodies[i].mass * speed;
        for j in i + 1..bodies.len() {
            let dx = bodies[i].x - bodies[j].x;
            let dy = bodies[i].y - bodies[j].y;
            let dz = bodies[i].z - bodies[j].z;
            let distance = (dx * dx + dy * dy + dz * dz).sqrt();
            e = e - bodies[i].mass * bodies[j].mass / distance;
        }
    }
    e
}

fn advance(bodies: &mut [Body; 5], dt: f64) {
    for i in 0..bodies.len() {
        for j in i + 1..bodies.len() {
            let dx = bodies[i].x - bodies[j].x;
            let dy = bodies[i].y - bodies[j].y;
            let dz = bodies[i].z - bodies[j].z;
            let square = dx * dx + dy * dy + dz * dz;
            let mag = dt / (square * square.sqrt());
            let mass_i = bodies[i].mass * mag;
            let mass_j = bodies[j].mass * mag;
            bodies[i].vx = bodies[i].vx - dx * mass_j;
            bodies[i].vy = bodies[i].vy - dy * mass_j;
            bodies[i].vz = bodies[i].vz - dz * mass_j;
            bodies[j].vx = bodies[j].vx + dx * mass_i;
            bodies[j].vy = bodies[j].vy + dy * mass_i;
            bodies[j].vz = bodies[j].vz + dz * mass_i;
        }
    }
    for i in 0..bodies.len() {
        bodies[i].x = bodies[i].x + dt * bodies[i].vx;
        bodies[i].y = bodies[i].y + dt * bodies[i].vy;
        bodies[i].z = bodies[i].z + dt * bodies[i].vz;
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let steps: i64 = args.first().map_or(5000000, |a| a.parse().unwrap_or(0));
    if args.len() > 1 || steps < 1 || steps > 1000000000 {
        println!("usage: nbody [STEPS]");
        std::process::exit(2);
    }
    let mut bodies = sun_and_planets();
    offset_momentum(&mut bodies);
    println!("{}", (energy(&bodies) * 1000000000.0) as i64);
    for _ in 0..steps {
        advance(&mut bodies, 0.01);
    }
    println!("{}", (energy(&bodies) * 1000000000.0) as i64);
}
