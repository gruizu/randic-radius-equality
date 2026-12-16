# The equality case in the Randić index–radius inequality

Ilić (arXiv:2612.21083, December 2026) proved that R(G) ≥ rad(G) for every connected graph G
other than the even paths, where R is the Randić index, and asked which graphs attain equality.
The expected answer is K1, P2 and the even cycles.

This repository contains a partial answer:

- **Theorem.** If R(G) = rad(G) and G is not K1, P2 or an even cycle, then G has a leaf, every bridge
  of G is a pendant edge, all degrees of G are perfect squares, no two leaves share a neighbour, and the
  core obtained by deleting the leaves is bridgeless with minimum degree ≥ 3.
- **Corollary.** For connected graphs of minimum degree ≥ 2, equality holds exactly for even cycles.
  The classification also holds for trees and unicyclic graphs.

## Contents

- `paper/note.tex`: the note with full proofs (draft).
- `lean/`: Lean 4 + Mathlib formalization (in progress). `RandicRadius/Inequalities.lean` proves the
  real-analytic inequalities behind every lemma. The graph-theoretic part is being added.
- `computations/`: exhaustive computer checks with nauty.

## Status

Work in progress. The proofs have been checked by hand; the Lean formalization is not yet complete.

## How this was made

The proofs were found with AI assistance (OpenAI GPT-6.3 Astra and Anthropic Claude), cross-checked by
hand and by machine.
