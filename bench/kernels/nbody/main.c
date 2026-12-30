// Kernel n-body in C: the same steps as main.vet, line for line. run.rs builds and compares them.
// `int64_t` and not `int`, because Vet has only 64-bit integers.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { COUNT = 5 };

typedef struct {
  double x, y, z, vx, vy, vz, mass;
} Body;

static double solar_mass(void) {
  return 4.0 * 3.141592653589793 * 3.141592653589793;
}

// Takes the speed for one day and the mass in Suns.
static Body planet(double x, double y, double z, double vx, double vy, double vz, double mass) {
  double days = 365.24;
  return (Body){x, y, z, vx * days, vy * days, vz * days, mass * solar_mass()};
}

static void sun_and_planets(Body *bodies) {
  bodies[0] = planet(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0);
  bodies[1] = planet(4.841431442464721, -1.1603200440274284, -0.10362204447112311, 0.001660076642744037, 0.007699011184197404, -0.0000690460016972063, 0.0009547919384243266);
  bodies[2] = planet(8.34336671824458, 4.124798564124305, -0.4035234171143214, -0.002767425107268624, 0.004998528012349172, 0.000023041729757376393, 0.0002858859806661308);
  bodies[3] = planet(12.894369562139131, -15.111151401698631, -0.22330757889265573, 0.002964601375647616, 0.0023784717395948095, -0.000029658956854023756, 0.00004366244043351563);
  bodies[4] = planet(15.379697114850917, -25.919314609987964, 0.17925877295037118, 0.0026806777249038932, 0.001628241700382423, -0.00009515922545197159, 0.000051513890204661145);
}

// Gives the Sun a speed that makes the total momentum zero.
static void offset_momentum(Body *bodies) {
  double px = 0.0, py = 0.0, pz = 0.0;
  for (int64_t i = 0; i < COUNT; i++) {
    px = px + bodies[i].vx * bodies[i].mass;
    py = py + bodies[i].vy * bodies[i].mass;
    pz = pz + bodies[i].vz * bodies[i].mass;
  }
  bodies[0].vx = -px / solar_mass();
  bodies[0].vy = -py / solar_mass();
  bodies[0].vz = -pz / solar_mass();
}

static double energy(const Body *bodies) {
  double e = 0.0;
  for (int64_t i = 0; i < COUNT; i++) {
    double speed = bodies[i].vx * bodies[i].vx + bodies[i].vy * bodies[i].vy + bodies[i].vz * bodies[i].vz;
    e = e + 0.5 * bodies[i].mass * speed;
    for (int64_t j = i + 1; j < COUNT; j++) {
      double dx = bodies[i].x - bodies[j].x;
      double dy = bodies[i].y - bodies[j].y;
      double dz = bodies[i].z - bodies[j].z;
      double distance = sqrt(dx * dx + dy * dy + dz * dz);
      e = e - bodies[i].mass * bodies[j].mass / distance;
    }
  }
  return e;
}

static void advance(Body *bodies, double dt) {
  for (int64_t i = 0; i < COUNT; i++) {
    for (int64_t j = i + 1; j < COUNT; j++) {
      double dx = bodies[i].x - bodies[j].x;
      double dy = bodies[i].y - bodies[j].y;
      double dz = bodies[i].z - bodies[j].z;
      double square = dx * dx + dy * dy + dz * dz;
      double mag = dt / (square * sqrt(square));
      double mass_i = bodies[i].mass * mag;
      double mass_j = bodies[j].mass * mag;
      bodies[i].vx = bodies[i].vx - dx * mass_j;
      bodies[i].vy = bodies[i].vy - dy * mass_j;
      bodies[i].vz = bodies[i].vz - dz * mass_j;
      bodies[j].vx = bodies[j].vx + dx * mass_i;
      bodies[j].vy = bodies[j].vy + dy * mass_i;
      bodies[j].vz = bodies[j].vz + dz * mass_i;
    }
  }
  for (int64_t i = 0; i < COUNT; i++) {
    bodies[i].x = bodies[i].x + dt * bodies[i].vx;
    bodies[i].y = bodies[i].y + dt * bodies[i].vy;
    bodies[i].z = bodies[i].z + dt * bodies[i].vz;
  }
}

int main(int argc, char **argv) {
  int64_t steps = argc > 1 ? strtoll(argv[1], NULL, 10) : 5000000;
  if (argc > 2 || steps < 1 || steps > 1000000000) {
    printf("usage: nbody [STEPS]\n");
    return 2;
  }
  Body bodies[COUNT];
  sun_and_planets(bodies);
  offset_momentum(bodies);
  printf("%lld\n", (long long)(energy(bodies) * 1000000000.0));
  for (int64_t step = 0; step < steps; step++) {
    advance(bodies, 0.01);
  }
  printf("%lld\n", (long long)(energy(bodies) * 1000000000.0));
  return 0;
}
