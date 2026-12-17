#!/usr/bin/env bash
# Mutation tests: each mutation weakens a constant or hypothesis; the build MUST fail.
set -u
cd "$(dirname "$0")/.."
fail=0
mutate() { # file, sed expression, description
  cp "$1" "$1.bak"
  sed -i "$2" "$1"
  if cmp -s "$1" "$1.bak"; then echo "MUTATION NOT APPLIED: $3"; fail=1
  elif lake env lean "$1" >/dev/null 2>&1; then echo "SURVIVED (bad): $3"; fail=1
  else echo "killed (good): $3"; fi
  mv "$1.bak" "$1"
}
mutate RandicRadius/Inequalities.lean 's|Real.sqrt (t \* (t - 1)) - (t - 1) < 1 / 2|Real.sqrt (t * (t - 1)) - (t - 1) < 1 / 3|' "f(t) < 1/3 instead of 1/2"
mutate RandicRadius/Inequalities.lean 's|3 / 2 - Real.sqrt 2 ≤ 2 - Real.sqrt 2|7 / 4 - Real.sqrt 2 ≤ 2 - Real.sqrt 2|' "bridge constant 7/4 instead of 3/2"
mutate RandicRadius/Inequalities.lean 's|(ha : 2 ≤ a) (hSx : Sx ≤ a - 1)|(ha : 2 ≤ a) (hSx : Sx ≤ 2 * a)|' "leaf lemma with false bound Sx ≤ 2a"
mutate RandicRadius/Bridgeless.lean 's|∀ v, G.degree v = 2 := by|∀ v, G.degree v = 3 := by|' "conclusion degree 3 instead of 2"
mutate RandicRadius/Bridge.lean 's|3 / 2 - Real.sqrt 2 ≤ 2 - Real.sqrt 2 - 1 / Real.sqrt (2 \* a)|2 - Real.sqrt 2 ≤ 2 - Real.sqrt 2 - 1 / Real.sqrt (2 * a)|' "bridge scalar bound raised to 2 - sqrt 2"
mutate RandicRadius/Bridge.lean 's|(hδ : ∀ v, 2 ≤ G.degree v) (heq : randic G = rad G) : ∀ v, G.degree v = 2 :=|(hδ : ∀ v, 1 ≤ G.degree v) (heq : randic G = rad G) : ∀ v, G.degree v = 2 :=|' "main theorem with minimum degree 1 (false: K_2)"
mutate RandicRadius/Section7.lean 's|1 / 2 - 1 / (8 \* a)|1 / 2 - 1 / (4 * a)|' "sharpened f bound with 1/(4a) (false for large a)"
mutate RandicRadius/Section7.lean 's|(h5 : 2 \* r ≤ 3 \* ℓ + 7)|(h5 : 2 * r ≤ 3 * ℓ + 9)|' "radius bound weakened to 2r ≤ 3l+9 (satisfiable: l=0, x=3, r=4.5, N=9)"
mutate RandicRadius/Section7Graph.lean 's|1 / Real.sqrt ((G.degree u : ℝ) \* G.degree v) / G.degree u < 6 := by|1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) / G.degree u < 5 := by|' "T < 5 instead of T < 6"
mutate RandicRadius/Section7Graph.lean 's|(1 / Real.sqrt (G.degree u)) < 3 / 2)|(1 / Real.sqrt (G.degree u)) < 2)|' "leaf budget 2 instead of 3/2"
mutate RandicRadius/Section7Graph.lean 's|randic (del G u v) = randic G - 1 / Real.sqrt|randic (del G u v) = randic G + 1 / Real.sqrt|' "edge-deletion formula with wrong sign"
mutate RandicRadius/Section7Graph.lean 's|- 1) ^ 2 < 12 \* randic G \* D := by|- 1) ^ 2 < 11 * randic G * D := by|' "order bound with 11 instead of 12"
mutate RandicRadius/Packing.lean 's|2 \* rad G ≤ Fintype.card V := by|3 * rad G ≤ Fintype.card V := by|' "radius bound n/3 instead of n/2 (false for paths)"
mutate RandicRadius/Lemma21.lean 's|2 \* k ≤ ℓ + 1 ∧ rad G ≤ 3 \* k + 3 := by|2 * k ≤ ℓ + 1 ∧ rad G ≤ 3 * k + 2 := by|' "packing radius 3k+2 instead of 3k+3"
mutate RandicRadius/Section7.lean 's|(h5 : r ≤ 3 \* k + 3) : False|(h5 : r ≤ 3 * k + 5) : False|' "index-centre radius bound 3k+5 (satisfiable: l=k=0, x=3, r=5, N=9)"
mutate RandicRadius/Lemma16.lean 's|randic (coreGraph G) + 2 / 3 \* ∑ u ∈ univ.filter (IsCore G),|randic (coreGraph G) + 3 / 4 * ∑ u ∈ univ.filter (IsCore G),|' "leaf budget constant 3/4 instead of 2/3"
mutate RandicRadius/Assembly.lean 's|G.degree u = 4 → leafCnt G u = 1) : False := by|G.degree u = 4 → leafCnt G u ≤ 1) : False := by|' "assembly without Lemma 18"
mutate RandicRadius/Lemma18.lean 's|^    1 ≤ leafCnt G v := by|    2 ≤ leafCnt G v := by|' "Lemma 18 claiming two leaves"
mutate RandicRadius/Classification.lean 's|    Fintype.card V ≤ 2 ∨ ((∀ v, G.degree v = 2) ∧ Even (Fintype.card V)) := by|    Fintype.card V ≤ 1 ∨ ((∀ v, G.degree v = 2) ∧ Even (Fintype.card V)) := by|' "classification without P2"
mutate RandicRadius/Theorem2.lean 's|rad (subG (vdel G z) (univ.erase z)) < rad G := by|rad (subG (vdel G z) (univ.erase z)) + 1 < rad G := by|' "leaf deletion lowers radius by 2"
mutate RandicRadius/Squares.lean 's|    ∀ u, IsSquare (G.degree u) := by|    ∀ u, IsSquare (G.degree u + 1) := by|' "degrees plus one are squares"
mutate RandicRadius/BridgeLeaf.lean 's|(u v : V) (hu3 : 3 ≤ G.degree u) (hv3 : 3 ≤ G.degree v) (hPu : P u)|(u v : V) (hu3 : 2 ≤ G.degree u) (hv3 : 2 ≤ G.degree v) (hPu : P u)|' "bridge lemma with degree-2 ends"
exit $fail
