# Computations

Exhaustive checks with [nauty](https://pallini.di.uniroma1.it/).

- `hr.c`: reads graph6 from stdin; reports graphs with R(G) = rad(G) and the minimum of H(G) - rad(G).
  Build: `cc -O2 -o hr hr.c -lm`. Run: `nauty-geng -c 10 | ./hr`.
- `gap.c`: minimum of R(G) - rad(G) over connected graphs with at least two independent cycles and a bridge.

Results (December 2026): among all connected graphs on at most 10 vertices, R(G) = rad(G) only for K1, P2 and even cycles.
