import Mathlib

/-! Real-analytic core of the equality-case lemmas for R(G) = rad(G). -/

open Real

/-- `f(t) = √(t(t-1)) - (t-1) < 1/2` for `t ≥ 1`. -/
theorem f_lt_half (t : ℝ) (ht : 1 ≤ t) : Real.sqrt (t * (t - 1)) - (t - 1) < 1 / 2 := by
  have h0 : 0 ≤ t * (t - 1) := by nlinarith
  have hlt : Real.sqrt (t * (t - 1)) < t - 1 / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- Key scalar step of the edge lemma: `√a·(a-1)·(1/√(a-1) - 1/√a) = f(a)`. -/
theorem edge_term (a : ℝ) (ha : 2 ≤ a) :
    Real.sqrt a * (a - 1) * (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a)
      = Real.sqrt (a * (a - 1)) - (a - 1) := by
  have h1 : 0 < a - 1 := by linarith
  have sa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have sa1 : 0 < Real.sqrt (a - 1) := Real.sqrt_pos.mpr h1
  have e1 : Real.sqrt (a - 1) * Real.sqrt (a - 1) = a - 1 := Real.mul_self_sqrt h1.le
  rw [Real.sqrt_mul (by linarith)]
  field_simp
  nlinarith [e1]

/-- Edge deletion (Lemma 2): with `Sx ≤ (a-1)/√b` and `Sy ≤ (b-1)/√a`, the change is negative. -/
theorem edge_deletion (a b Sx Sy : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hSx : Sx ≤ (a - 1) / Real.sqrt b) (hSy : Sy ≤ (b - 1) / Real.sqrt a) :
    -(1 / Real.sqrt (a * b)) + (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * Sx
      + (1 / Real.sqrt (b - 1) - 1 / Real.sqrt b) * Sy < 0 := by
  have sa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have sb : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by linarith)
  have ca : 0 ≤ 1 / Real.sqrt (a - 1) - 1 / Real.sqrt a := by
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    exact Real.sqrt_le_sqrt (by linarith)
  have cb : 0 ≤ 1 / Real.sqrt (b - 1) - 1 / Real.sqrt b := by
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    exact Real.sqrt_le_sqrt (by linarith)
  have fa := f_lt_half a (by linarith)
  have fb := f_lt_half b (by linarith)
  rw [← edge_term a ha] at fa
  rw [← edge_term b hb] at fb
  have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul (by linarith) b
  rw [hab]
  -- multiply through by √a√b > 0
  have key : Real.sqrt a * Real.sqrt b *
      (-(1 / (Real.sqrt a * Real.sqrt b)) + (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * Sx
        + (1 / Real.sqrt (b - 1) - 1 / Real.sqrt b) * Sy) < 0 := by
    have e : Real.sqrt a * Real.sqrt b * (1 / (Real.sqrt a * Real.sqrt b)) = 1 := by
      field_simp
    have t1 : Real.sqrt a * Real.sqrt b * ((1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * Sx)
        ≤ Real.sqrt a * (a - 1) * (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) := by
      have : Real.sqrt b * Sx ≤ a - 1 := by
        rw [le_div_iff₀ sb] at hSx; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg sa.le ca)]
    have t2 : Real.sqrt a * Real.sqrt b * ((1 / Real.sqrt (b - 1) - 1 / Real.sqrt b) * Sy)
        ≤ Real.sqrt b * (b - 1) * (1 / Real.sqrt (b - 1) - 1 / Real.sqrt b) := by
      have : Real.sqrt a * Sy ≤ b - 1 := by
        rw [le_div_iff₀ sa] at hSy; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg sb.le cb)]
    nlinarith [e, t1, t2]
  have hpos : 0 < Real.sqrt a * Real.sqrt b := mul_pos sa sb
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hpos.le hcon]

/-- Leaf deletion (Lemma 3): with `Sx ≤ a - 1` (all degrees ≥ 1), deleting a leaf lowers `R`. -/
theorem leaf_deletion (a Sx : ℝ) (ha : 2 ≤ a) (hSx : Sx ≤ a - 1) :
    0 < 1 / Real.sqrt a - (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * Sx := by
  have sa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have ca : 0 ≤ 1 / Real.sqrt (a - 1) - 1 / Real.sqrt a := by
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    exact Real.sqrt_le_sqrt (by linarith)
  have fa := f_lt_half a (by linarith)
  rw [← edge_term a ha] at fa
  have h1 : (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * Sx
      ≤ (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * (a - 1) :=
    mul_le_mul_of_nonneg_left hSx ca
  -- √a·(a-1)·c < 1/2 < 1, so (a-1)·c < 1/√a
  have h2 : (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) * (a - 1) < 1 / Real.sqrt a := by
    rw [lt_div_iff₀ sa]; nlinarith
  linarith

/-- Bridge replacement (Lemma 6): the algebraic bound `≥ 3/2 - √2 > 0`. -/
theorem bridge_decrease (x y : ℝ) (hx : x ≤ 1 / Real.sqrt 2) (hy : y ≤ 1 / Real.sqrt 2) :
    3 / 2 - Real.sqrt 2 ≤ 2 - Real.sqrt 2 - (x + y) / Real.sqrt 2 + x * y ∧
      0 < 3 / 2 - Real.sqrt 2 := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s2p : 0 < Real.sqrt 2 := by positivity
  have hid : 2 - Real.sqrt 2 - (x + y) / Real.sqrt 2 + x * y
      = 3 / 2 - Real.sqrt 2 + (1 / Real.sqrt 2 - x) * (1 / Real.sqrt 2 - y) := by
    field_simp
    nlinarith [s2]
  refine ⟨?_, ?_⟩
  · rw [hid]
    have := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    linarith
  · have : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Lemma 4's rooted bound rearranged: the new path contributes `1/√(2a) + (h-1)/2 + 1/√2`. -/
theorem rooted_rearrange (S h a : ℝ)
    (hR : h + 1 ≤ S + 1 / Real.sqrt (2 * a) + (h - 1) / 2 + 1 / Real.sqrt 2) :
    h / 2 + 3 / 2 - 1 / Real.sqrt 2 - 1 / Real.sqrt (2 * a) ≤ S := by
  linarith
