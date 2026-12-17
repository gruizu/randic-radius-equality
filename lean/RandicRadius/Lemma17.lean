import RandicRadius.Lemma16

/-!
# Lemma 17 (deleting a vertex of degree 4), graph level

`vdel G v` is `G` with all edges at `v` removed (`v` becomes isolated, which does not change
`R`). If `a_v = 4` and every neighbour of `v` has degree `≥ 2`, then `R(G - v) < R(G)`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)

def vdel : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance : DecidableRel (vdel G v).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x ≠ v ∧ y ≠ v))

lemma vdel_adj (x y : V) : (vdel G v).Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := Iff.rfl

lemma vdel_degree (x : V) (hx : x ≠ v) :
    (vdel G v).degree x + (if G.Adj x v then 1 else 0) = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have e : (vdel G v).neighborFinset x = (G.neighborFinset x).erase v := by
    ext y; simp [vdel_adj, hx, and_comm]
  rw [e]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simpa using h)]
    have : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨v, by simpa using h⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simpa using h)]; simp

lemma vdel_degree_v : (vdel G v).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext y; simp [vdel_adj]

/-- The increase of the inverse square-root degree at `x`. -/
noncomputable def incr (x : V) : ℝ := 1 / Real.sqrt ((vdel G v).degree x) - 1 / Real.sqrt (G.degree x)

lemma T_vdel_pointwise (x y : V) :
    T (vdel G v) x y - T G x y ≤
      (if (vdel G v).Adj x y then 1 * incr G v x + 1 * incr G v y else 0)
      - (if G.Adj x y ∧ (x = v ∨ y = v) then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0) := by
  unfold T
  by_cases hd : (vdel G v).Adj x y
  · have hxy := hd.1
    have hxv := hd.2.1
    have hyv := hd.2.2
    rw [if_pos hd, if_pos hxy, if_pos hd, if_neg (by tauto)]
    have dx := vdel_degree G v x hxv
    have dy := vdel_degree G v y hyv
    have dx1 : 1 ≤ (vdel G v).degree x := one_le_degree_of_adj _ x y hd
    have dy1 : 1 ≤ (vdel G v).degree y := one_le_degree_of_adj _ y x hd.symm
    have hxle : ((vdel G v).degree x : ℝ) ≤ G.degree x := by
      have : (vdel G v).degree x ≤ G.degree x := by split_ifs at dx <;> omega
      exact_mod_cast this
    have hyle : ((vdel G v).degree y : ℝ) ≤ G.degree y := by
      have : (vdel G v).degree y ≤ G.degree y := by split_ifs at dy <;> omega
      exact_mod_cast this
    have dx1' : (1 : ℝ) ≤ (vdel G v).degree x := by exact_mod_cast dx1
    have dy1' : (1 : ℝ) ≤ (vdel G v).degree y := by exact_mod_cast dy1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← one_div_mul_one_div,
      ← one_div_mul_one_div]
    have hmono : ∀ p q : ℝ, 0 < p → p ≤ q → 1 / Real.sqrt q ≤ 1 / Real.sqrt p := by
      intro p q hp hpq
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hpq)
    have h1 : ∀ p : ℝ, 1 ≤ p → 1 / Real.sqrt p ≤ 1 := by
      intro p hp
      have := hmono 1 p one_pos hp
      simpa using this
    have := charge (1 / Real.sqrt (G.degree x)) (1 / Real.sqrt ((vdel G v).degree x))
      (1 / Real.sqrt (G.degree y)) (1 / Real.sqrt ((vdel G v).degree y)) 1
      (hmono _ _ (by linarith) hxle) (hmono _ _ (by linarith) hyle)
      (h1 _ dy1') (h1 _ (by linarith))
    unfold incr
    linarith
  · rw [if_neg hd, if_neg hd]
    by_cases hxy : G.Adj x y
    · have hv : x = v ∨ y = v := by
        by_contra h; push Not at h; exact hd ⟨hxy, h.1, h.2⟩
      rw [if_pos hxy, if_pos ⟨hxy, hv⟩]
    · rw [if_neg hxy, if_neg (fun h => hxy h.1)]

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)

lemma sum_adj_row (H : SimpleGraph V) [DecidableRel H.Adj] (g : V → ℝ) :
    ∑ x, ∑ y, (if H.Adj x y then g x else 0) = ∑ x, (H.degree x : ℝ) * g x := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.neighborFinset_eq_filter,
    SimpleGraph.card_neighborFinset_eq_degree]

lemma sum_adj_col (H : SimpleGraph V) [DecidableRel H.Adj] (g : V → ℝ) :
    ∑ x, ∑ y, (if H.Adj x y then g y else 0) = ∑ x, (H.degree x : ℝ) * g x := by
  rw [Finset.sum_comm, ← sum_adj_row H g]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  simp only [H.adj_comm]

/-- Lemma 17, graph level. -/
theorem randic_vdel_lt (hv4 : G.degree v = 4) :
    randic (vdel G v) < randic G := by
  have hpt := T_vdel_pointwise G v
  have hsplit : ∀ x y, (if (vdel G v).Adj x y then 1 * incr G v x + 1 * incr G v y else 0)
      = (if (vdel G v).Adj x y then incr G v x else 0) + (if (vdel G v).Adj x y then incr G v y else 0) := by
    intro x y; split_ifs <;> ring
  have hB : ∀ x y, (if x = v ∧ G.Adj v y then 1 / Real.sqrt ((G.degree v : ℝ) * G.degree y) else 0)
      + (if y = v ∧ G.Adj x v then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree v) else 0)
      ≤ (if G.Adj x y ∧ (x = v ∨ y = v) then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0) := by
    intro x y
    by_cases h1 : x = v ∧ G.Adj v y
    · obtain ⟨rfl, h⟩ := h1
      have : ¬ (y = x ∧ G.Adj x x) := fun h' => G.loopless.irrefl x h'.2
      rw [if_pos ⟨rfl, h⟩, if_neg this, if_pos ⟨h, Or.inl rfl⟩, add_zero]
    · by_cases h2 : y = v ∧ G.Adj x v
      · obtain ⟨rfl, h⟩ := h2
        rw [if_neg h1, if_pos ⟨rfl, h⟩, if_pos ⟨h, Or.inr rfl⟩, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]; split_ifs <;> positivity
  have hsum : ∑ x, ∑ y, T (vdel G v) x y - ∑ x, ∑ y, T G x y ≤
      2 * ∑ x, ((vdel G v).degree x : ℝ) * incr G v x
      - 2 * ∑ y ∈ univ.filter (G.Adj v), 1 / Real.sqrt ((G.degree v : ℝ) * G.degree y) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x, ∑ y, ((if (vdel G v).Adj x y then 1 * incr G v x + 1 * incr G v y else 0)
          - ((if x = v ∧ G.Adj v y then 1 / Real.sqrt ((G.degree v : ℝ) * G.degree y) else 0)
            + (if y = v ∧ G.Adj x v then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree v) else 0))) := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
          have := hpt x y; have := hB x y; linarith
      _ = _ := by
          simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [sum_adj_row (vdel G v) (incr G v), sum_adj_col (vdel G v) (incr G v),
            sum_indf_x v (G.Adj v) (fun y => 1 / Real.sqrt ((G.degree v : ℝ) * G.degree y)),
            sum_indf_y v (fun x => G.Adj x v) (fun x => 1 / Real.sqrt ((G.degree x : ℝ) * G.degree v))]
          have e : ∑ y ∈ univ.filter (fun x => G.Adj x v), 1 / Real.sqrt ((G.degree y : ℝ) * G.degree v)
              = ∑ y ∈ univ.filter (G.Adj v), 1 / Real.sqrt ((G.degree v : ℝ) * G.degree y) := by
            have hf : univ.filter (fun x => G.Adj x v) = univ.filter (G.Adj v) := by
              ext; simp [G.adj_comm]
            rw [hf]; exact Finset.sum_congr rfl (fun y _ => by rw [mul_comm])
          rw [e]; ring
  -- evaluate Σ deg' · incr
  have hrow : ∀ x, ((vdel G v).degree x : ℝ) * incr G v x
      = if G.Adj v x then ((G.degree x : ℝ) - 1) * ca (G.degree x) else 0 := by
    intro x
    by_cases hxv : x = v
    · subst hxv; rw [vdel_degree_v, if_neg (G.loopless.irrefl x)]; simp
    have hd := vdel_degree G v x hxv
    by_cases ha : G.Adj v x
    · rw [if_pos ha]
      rw [if_pos ha.symm] at hd
      have : ((vdel G v).degree x : ℝ) = G.degree x - 1 := by
        have : ((vdel G v).degree x : ℝ) + 1 = G.degree x := by exact_mod_cast hd
        linarith
      unfold incr; rw [this]; unfold ca; rfl
    · rw [if_neg ha]
      rw [if_neg (fun h => ha h.symm)] at hd
      unfold incr; rw [show (vdel G v).degree x = G.degree x by omega]; simp
  rw [Finset.sum_congr rfl (fun x _ => hrow x), ← Finset.sum_filter] at hsum
  -- each neighbour contributes a negative amount
  have hneg : ∀ y ∈ univ.filter (G.Adj v), ((G.degree y : ℝ) - 1) * ca (G.degree y)
      - 1 / Real.sqrt ((G.degree v : ℝ) * G.degree y) < 0 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have ha1 : (1 : ℝ) ≤ G.degree y := by exact_mod_cast one_le_degree_of_adj G y v hy.symm
    have hF := ca_mul_pred (G.degree y) ha1
    have hf := f_lt_half_sub (G.degree y) ha1
    rw [mul_comm, hF, hv4]
    set f := Real.sqrt ((G.degree y : ℝ) * (G.degree y - 1)) - (G.degree y - 1) with hfdef
    have e : Real.sqrt (((4 : ℕ) : ℝ) * G.degree y) = 2 * Real.sqrt (G.degree y) := by
      rw [Real.sqrt_mul (by norm_num)]
      congr 1
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    have hs : 0 < Real.sqrt (G.degree y) := Real.sqrt_pos.mpr (by linarith)
    have hpos : 0 < 1 / (8 * (G.degree y : ℝ)) := by positivity
    rw [show 1 / (2 * Real.sqrt (G.degree y)) = 1 / 2 * (1 / Real.sqrt (G.degree y)) by
      field_simp]
    have hi : 0 < 1 / Real.sqrt (G.degree y) := by positivity
    nlinarith
  have hne : (univ.filter (G.Adj v)).Nonempty := by
    rw [← SimpleGraph.neighborFinset_eq_filter, Finset.nonempty_iff_ne_empty]
    intro h
    have := SimpleGraph.card_neighborFinset_eq_degree G v
    rw [h, hv4] at this; simp at this
  have hlt := Finset.sum_lt_sum_of_nonempty hne hneg
  rw [Finset.sum_sub_distrib, Finset.sum_const_zero] at hlt
  rw [randic_eq, randic_eq]
  linarith

end

end RR
