# Graphs whose Randić index equals their radius

**Author:** Gonzalo Ruiz Utrilla (Madrid, Spain). AI assistance is declared below.

**Cite as:** G. Ruiz Utrilla, *Graphs whose Randić index equals their radius*, Zenodo (2026), [doi:10.5281/zenodo.25286625](https://doi.org/10.5281/zenodo.25286625) (all versions). Version 3 (current; corrections to v2): [10.5281/zenodo.25299783](https://doi.org/10.5281/zenodo.25299783); version 2 (full classification): [10.5281/zenodo.25290903](https://doi.org/10.5281/zenodo.25290903); version 1 (minimum degree ≥ 2 only): [10.5281/zenodo.25286628](https://doi.org/10.5281/zenodo.25286628).

Ilić ([arXiv:2612.21083](https://arxiv.org/abs/2612.21083), 13 December 2026) proved that
R(G) ≥ rad(G) for every connected graph G other than the even paths P_{2s} (s ≥ 2), where R is the
Randić index, and left open which graphs attain equality. The expected answer is K1, P2 and the even
cycles.

**Main result (version 2, 16 December 2026).** Assuming Ilić's theorem, R(G) = rad(G) holds exactly
for K1, P2 and the even cycles. The full proof is on paper (paper/note.pdf, Section 7 for the last
case) and was refereed adversarially by GPT-6.3 Astra (verdict: minor revision, fixes applied).

**Lean 4 (17 December 2026): the whole classification is formalized** (`RR.classification` in
`lean/RandicRadius/Classification.lean`): a connected graph with R(G) = rad(G) has at most two
vertices (K1, P2) or is 2-regular of even order (an even cycle). The only hypotheses are two published
theorems stated explicitly: Ilić's theorem (`RR.IlicStatement`) and a consequence of Besicovitch's
theorem on square roots (`RR.BesicovitchStatement`, not in Mathlib).

## Results and their status

| Statement | Paper proof | Lean 4 |
|---|---|---|
| Real-analytic inequalities behind every lemma (edge deletion, leaf deletion, bridge constant 3/2 − √2) | ✅ | ✅ compiled |
| Deleting an edge minimising d_u + d_v strictly lowers R (graph level) | ✅ | ✅ compiled |
| **Bridgeless case:** a connected bridgeless graph with all degrees ≥ 2 and R = rad is 2-regular, i.e. an even cycle | ✅ | ✅ compiled (Ilić's theorem as an explicit hypothesis) |
| **Bridge theorem:** in any graph with R = rad, every bridge is a pendant edge | ✅ | ✅ compiled (`RR.no_bridge`, and `RR.no_bridge'` with leaves) |
| **Main theorem:** for connected G with minimum degree ≥ 2, R = rad forces G to be 2-regular, i.e. a cycle (`RR.main_delta_two`) | ✅ | ✅ compiled (Ilić's theorem as an explicit hypothesis) |
| Leaves: all degrees perfect squares, no two leaves share a neighbour, deleting a leaf lowers the radius, core connected and bridgeless with δ ≥ 3, R(G) − R(F) < 1 | ✅ | ✅ compiled (`RR.degrees_square`, `RR.leaf_unique`, `RR.leaf_crit`, `RR.core_RF`) |
| **Remaining case (bridgeless core with private leaves): no such graph exists** (summed edge deletion + distance-3 packing, Section 7, Lemmas 15–21) | ✅ | ✅ compiled (`RR.section7_assembled`, `RR.lemma18`, `RR.leaf_case_impossible`) |
| **Full classification:** R = rad iff G ∈ {K1, P2, C_2k} | ✅ | ✅ compiled (`RR.classification`; hypotheses: Ilić and Besicovitch) |
| Numerical core of Section 7 (sharpened f bound, leaf budget step, final case analysis) | ✅ | ✅ compiled (`section7_final`) |

"Compiled" means: built from scratch by GitHub Actions, no `sorry`, and `#print axioms` shows only
`propext`, `Classical.choice` and `Quot.sound` (see `lean/Check.lean`). Ilić's theorem is not an
axiom: it appears as the explicit hypothesis `RR.IlicStatement`, because his Lean development is not
public. Likewise `RR.BesicovitchStatement` says that a combination of square roots of positive
integers with positive rational coefficients is rational only if every integer is a perfect square,
which follows from Besicovitch (1940); it is used only to show that all degrees are perfect squares.
The converse direction (K1, P2 and the even cycles do attain equality) is elementary and is not
formalized. CI also runs mutation tests (`lean/scripts/mutate.sh`): each one changes a constant or the
conclusion to a false statement and must make the build fail.

## Contents

- `paper/note.tex`, `paper/note.pdf`: the note with full proofs.
- `review/`: the adversarial referee reports and what was changed.
- `lean/`: Lean 4 + Mathlib formalization.
- `computations/`: exhaustive checks with nauty. No other equality graph exists on ≤ 11 vertices (all 1,006,700,565 connected graphs on 11 vertices checked).

## Prior work

- A. Ilić, arXiv:2612.21083 (2026): the inequality and the open question.
- H. Deng, Z. Tang, J. Zhang, Filomat 29 (2015), arXiv:1210.2543: using the harmonic index, R(T) > rad(T) + 1/15
  for every tree other than K1 and the even paths, and R(G) ≥ rad(G) for unicyclic graphs. This already settles the
  equality question for trees; our proof of that case is independent.
- M. Cygan, M. Pilipczuk, R. Škrekovski, MATCH 67 (2012); M. I. Doig, arXiv:2309.11613 (2023);
  Z. Dvořák, B. Lidický, R. Škrekovski, European J. Combin. 32 (2011).

To our knowledge (arXiv search on 16 December 2026) the equality classification had not been
published before this work; corrections are welcome via issues.

## How this was made

The proofs were found with AI assistance: OpenAI GPT-6.3 Astra proposed arguments and Anthropic
Claude checked them line by line, ran the computations and wrote the Lean code. Everything here is
work in progress and has not been peer reviewed.
