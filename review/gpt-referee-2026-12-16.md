# Adversarial review by GPT-6.3 Astra (16 December 2026)

Prompt: act as a hostile referee, check every lemma line by line, try to build counterexamples.

**Verdict: minor revision; no counterexample to the main theorem or substantive failure of its proof found.**

Issues raised and how they were handled:

1. Lemma 2 (edge deletion): the sentence "the hypotheses hold whenever uv minimises d_u + d_v" is false as
   written (P3: an endpoint has degree 1). Fixed: only the two neighbourhood inequalities follow from
   minimality; a, b ≥ 2 is a separate hypothesis (always satisfied where the lemma is used).
2. Proof of the main theorem: R(F) > rad(F) needs Ilić's theorem (F is not a path) together with the
   corollary (F is not a cycle). Fixed.
3. Final remark: the structural conditions alone cannot be "ruled out" (K4 with a pendant leaf at each
   vertex satisfies them, with R = 7/2 > rad = 2). Fixed by adding "with R(G) = rad(G)".

All other lemmas (leaf deletion, squarefree restriction, leaf criticality, trees, rooted bound,
radius-preserving replacement, decrease by 3/2 − √2, bridge theorem, minimum-degree-two corollary) were
judged correct, including boundary cases (h = 1, h = j, a = 2 or b = 2, triangles).
