import Mathlib

/-!
# Real-number core of Section 7 (the case with leaves)

These lemmas are the purely numerical steps of Section 7 of the note:
* `f_lt_half_sub`: the sharpened estimate `f(a) < 1/2 - 1/(8a)` used for `T < 6`;
* `leaf_budget_step`: each leaf deletion lowers `R` by more than `2/(3√a)`;
* `section7_final`: the final case analysis (packing vs. order bound) is contradictory.
The graph-level inputs (identity (eq:sum), Cauchy–Schwarz, packing) are hypotheses here.
-/

open Real

/-- `f(a) = √(a(a-1)) - (a-1) < 1/2 - 1/(8a)` for `a ≥ 1`. -/
theorem f_lt_half_sub (a : ℝ) (ha : 1 ≤ a) :
    Real.sqrt (a * (a - 1)) - (a - 1) < 1 / 2 - 1 / (8 * a) := by
  set s := Real.sqrt (a * (a - 1)) with hsdef
  have h0 : 0 ≤ a * (a - 1) := by nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = a * (a - 1) := Real.sq_sqrt h0
  have hslt : s < a - 1 / 2 := by
    rw [hsdef, Real.sqrt_lt' (by linarith)]; nlinarith
  have hsa : s < a := by linarith
  have hu : 0 < a - 1 / 2 - s := by linarith
  have huv : (a - 1 / 2 - s) * (a - 1 / 2 + s) = 1 / 4 := by nlinarith
  have hv : a - 1 / 2 + s < 2 * a := by linarith
  have key : 1 < 8 * a * (a - 1 / 2 - s) := by
    have := mul_lt_mul_of_pos_left hv hu
    nlinarith
  have ha0 : 0 < a := by linarith
  have : 1 / (8 * a) < a - 1 / 2 - s := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- Leaf-budget step: `1 - f/√3 > 2/3` whenever `f < 1/2`. -/
theorem leaf_budget_step (f : ℝ) (hf : f < 1 / 2) : 2 / 3 < 1 - f / Real.sqrt 3 := by
  have h3 : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 3 := by positivity
  have : f / Real.sqrt 3 < 1 / 3 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  linarith

/-- Final contradiction of Section 7. Here `x = √Δ`, `ℓ` is the number of packing
vertices after the first, and the hypotheses are Lemmas 20 and 21 of the note:
`(N-1)² < 12 r Δ`, `3N - 2 ≤ 2 r √Δ`, `N ≥ Δ + 4ℓ`, `N ≥ Δ + 9ℓ - 10`,
`r ≤ ⌈3ℓ/2⌉ + 3` (in the weaker form `2r ≤ 3ℓ + 7`), and `Δ ≥ 9`. -/
theorem section7_final (N r x : ℝ) (ℓ : ℕ) (hx : 3 ≤ x)
    (h1 : (N - 1) ^ 2 < 12 * r * x ^ 2)
    (h2 : 3 * N - 2 ≤ 2 * r * x)
    (h3 : x ^ 2 + 4 * ℓ ≤ N)
    (h4 : x ^ 2 + 9 * ℓ - 10 ≤ N)
    (h5 : 2 * r ≤ 3 * ℓ + 7) : False := by
  have hx0 : 0 ≤ x := by linarith
  have hD : 9 ≤ x ^ 2 := by nlinarith
  by_cases hl : 5 ≤ ℓ
  · have hl' : (5 : ℝ) ≤ ℓ := by exact_mod_cast hl
    -- (N-1)² ≥ (Δ + 9ℓ - 11)² ≥ 4Δ(9ℓ - 11)
    have hA : 0 ≤ x ^ 2 + 9 * ℓ - 11 := by nlinarith
    have hB : (x ^ 2 + 9 * ℓ - 11) ^ 2 ≤ (N - 1) ^ 2 := by
      have : x ^ 2 + 9 * ℓ - 11 ≤ N - 1 := by linarith
      nlinarith
    have hC : 4 * x ^ 2 * (9 * ℓ - 11) ≤ (x ^ 2 + 9 * ℓ - 11) ^ 2 := by
      nlinarith [sq_nonneg (x ^ 2 - (9 * ℓ - 11))]
    have hE : 12 * r * x ^ 2 ≤ 6 * (3 * ℓ + 7) * x ^ 2 := by
      have : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    have : 4 * x ^ 2 * (9 * ℓ - 11) < 6 * (3 * ℓ + 7) * x ^ 2 := by linarith
    nlinarith
  · push Not at hl
    -- 3x² + 12ℓ - 2 ≤ (3ℓ + 7) x
    have hk : 3 * x ^ 2 + 12 * ℓ - 2 ≤ (3 * ℓ + 7) * x := by
      have : 2 * r * x ≤ (3 * ℓ + 7) * x := mul_le_mul_of_nonneg_right h5 hx0
      nlinarith
    interval_cases ℓ <;> push_cast at hk <;> nlinarith [sq_nonneg (x - 5 / 3), sq_nonneg (x - 13 / 6),
      sq_nonneg (x - 8 / 3), sq_nonneg (x - 19 / 6)]

/-- Variant of `section7_final` with the radius bound `r ≤ 3k + 3`, `2k ≤ ℓ + 1`
(i.e. `r ≤ 3⌈ℓ/2⌉ + 3`), which is what the packing lemma gives when the centre is taken
among the packing vertices. -/
theorem section7_final_idx (N r x : ℝ) (ℓ k : ℕ) (hx : 3 ≤ x)
    (h1 : (N - 1) ^ 2 < 12 * r * x ^ 2)
    (h2 : 3 * N - 2 ≤ 2 * r * x)
    (h3 : x ^ 2 + 4 * ℓ ≤ N)
    (h4 : x ^ 2 + 9 * ℓ - 10 ≤ N)
    (hk : 2 * k ≤ ℓ + 1)
    (h5 : r ≤ 3 * k + 3) : False := by
  have hx0 : 0 ≤ x := by linarith
  have hD : 9 ≤ x ^ 2 := by nlinarith
  have hk' : (2 * k : ℝ) ≤ ℓ + 1 := by exact_mod_cast hk
  by_cases hl : 6 ≤ ℓ
  · have hl' : (6 : ℝ) ≤ ℓ := by exact_mod_cast hl
    have hA : 0 ≤ x ^ 2 + 9 * ℓ - 11 := by nlinarith
    have hB : (x ^ 2 + 9 * ℓ - 11) ^ 2 ≤ (N - 1) ^ 2 := by
      have : x ^ 2 + 9 * ℓ - 11 ≤ N - 1 := by linarith
      nlinarith
    have hC : 4 * x ^ 2 * (9 * ℓ - 11) ≤ (x ^ 2 + 9 * ℓ - 11) ^ 2 := by
      nlinarith [sq_nonneg (x ^ 2 - (9 * ℓ - 11))]
    have h5' : 2 * r ≤ 3 * ℓ + 9 := by linarith
    have hE : 12 * r * x ^ 2 ≤ 6 * (3 * ℓ + 9) * x ^ 2 := by
      have : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    have : 4 * x ^ 2 * (9 * ℓ - 11) < 6 * (3 * ℓ + 9) * x ^ 2 := by linarith
    nlinarith
  · push Not at hl
    have hq : 3 * x ^ 2 + 12 * ℓ - 2 ≤ 2 * (3 * k + 3) * x := by
      have : 2 * r * x ≤ 2 * (3 * k + 3) * x := by nlinarith
      nlinarith
    have hk3 : k ≤ 3 := by omega
    interval_cases ℓ <;> interval_cases k
    all_goals first
      | omega
      | (push_cast at hq; nlinarith [sq_nonneg (x - 2), sq_nonneg (x - 3), sq_nonneg (x - 4)])
