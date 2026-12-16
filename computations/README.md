# Computations

Exhaustive checks with [nauty](https://pallini.di.uniroma1.it/).

- `hr.c`: reads graph6 from stdin; reports graphs with R(G) = rad(G) and the minimum of H(G) - rad(G).
  Build: `cc -O2 -o hr hr.c -lm`. Run: `nauty-geng -c 10 | ./hr`.
- `gap.c`: minimum of R(G) - rad(G) over connected graphs with at least two independent cycles and a bridge.

Results (December 2026): among all connected graphs on at most 10 vertices, R(G) = rad(G) only for K1, P2 and even cycles.

- `eq11.c`: faster bitset version (also checks Ilić's inequality R ≥ rad on every graph). Build: `cc -O2 -o eq11 eq11.c -lm`.
  Run in parallel parts: `nauty-geng -cq 11 $r/4 | ./eq11` for r = 0..3.
  `results_n11.txt`: all 1,006,700,565 connected graphs on 11 vertices (the full count, OEIS A001349). No graph has R = rad
  (as expected: C_11 is odd), and none violates Ilić's inequality. The smallest R − rad outside {K1, P2, C_2k} is 0.2700556.
