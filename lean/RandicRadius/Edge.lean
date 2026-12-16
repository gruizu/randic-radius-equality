import RandicRadius.Basic
import RandicRadius.Inequalities

open Finset

set_option linter.unusedSectionVars false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)

/-- `G - uv`. -/
abbrev del : SimpleGraph V := G.deleteEdges {s(u, v)}

instance : DecidableRel (del G u v).Adj := fun x y => by
  unfold del; rw [SimpleGraph.deleteEdges_adj]; infer_instance

lemma del_adj (x y : V) : (del G u v).Adj x y ↔ G.Adj x y ∧ ¬ s(x, y) = s(u, v) := by
  simp [del]

lemma del_neighborFinset (x : V) :
    (del G u v).neighborFinset x = (G.neighborFinset x).filter (fun y => ¬ s(x, y) = s(u, v)) := by
  ext y; simp

lemma del_degree_other (x : V) (hu : x ≠ u) (hv : x ≠ v) : (del G u v).degree x = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    del_neighborFinset, filter_true_of_mem]
  intro y _ h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction

lemma del_degree_u (h : G.Adj u v) : (del G u v).degree u + 1 = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    del_neighborFinset]
  have : (G.neighborFinset u).filter (fun y => ¬ s(u, y) = s(u, v)) = (G.neighborFinset u).erase v := by
    ext y; simp only [mem_filter, mem_erase, Sym2.congr_right]; tauto
  rw [this, card_erase_of_mem (by simpa using h)]
  have : 0 < #(G.neighborFinset u) := card_pos.mpr ⟨v, by simpa using h⟩
  omega

lemma del_degree_v (h : G.Adj u v) : (del G u v).degree v + 1 = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    del_neighborFinset]
  have : (G.neighborFinset v).filter (fun y => ¬ s(v, y) = s(u, v)) = (G.neighborFinset v).erase u := by
    ext y; simp only [mem_filter, mem_erase, Sym2.eq_swap (a := u), Sym2.congr_right]; tauto
  rw [this, card_erase_of_mem (by simpa using h.symm)]
  have : 0 < #(G.neighborFinset v) := card_pos.mpr ⟨u, by simpa using h.symm⟩
  omega

end

/-- Contribution of an ordered pair. -/
noncomputable def T (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0

lemma randic_eq (G : SimpleGraph V) [DecidableRel G.Adj] : randic G = (1 / 2) * ∑ x, ∑ y, T G x y := rfl


/-- `c(a) = 1/√(a-1) - 1/√a`. -/
noncomputable def ca (a : ℝ) : ℝ := 1 / Real.sqrt (a - 1) - 1 / Real.sqrt a

lemma ca_nonneg (a : ℝ) (ha : 2 ≤ a) : 0 ≤ ca a := by
  unfold ca; rw [sub_nonneg]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
  exact Real.sqrt_le_sqrt (by linarith)

lemma step_bound (p q r : ℝ) (hp : 2 ≤ p) (hr : 0 < r) (hq : r ≤ q) :
    1 / Real.sqrt ((p - 1) * q) - 1 / Real.sqrt (p * q) ≤ ca p / Real.sqrt r := by
  have hq0 : 0 < q := lt_of_lt_of_le hr hq
  rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have sq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have sr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have e : 1 / (Real.sqrt (p - 1) * Real.sqrt q) - 1 / (Real.sqrt p * Real.sqrt q)
      = ca p / Real.sqrt q := by
    unfold ca; field_simp
  rw [e]
  apply div_le_div_of_nonneg_left (ca_nonneg p hp) sr (Real.sqrt_le_sqrt hq)

lemma step_bound' (p q r : ℝ) (hp : 2 ≤ p) (hr : 0 < r) (hq : r ≤ q) :
    1 / Real.sqrt (q * (p - 1)) - 1 / Real.sqrt (q * p) ≤ ca p / Real.sqrt r := by
  rw [mul_comm q, mul_comm q]; exact step_bound p q r hp hr hq

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)

lemma T_pointwise (h : G.Adj u v) (hdu : 2 ≤ G.degree u) (hdv : 2 ≤ G.degree v)
    (hu : ∀ y, G.Adj u y → y ≠ v → G.degree v ≤ G.degree y)
    (hv : ∀ y, G.Adj v y → y ≠ u → G.degree u ≤ G.degree y) (x y : V) :
    T (del G u v) x y - T G x y ≤
      (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then
          -(1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)) else 0)
      + (if x = u ∧ y ≠ v ∧ G.Adj u y then ca (G.degree u) / Real.sqrt (G.degree v) else 0)
      + (if y = u ∧ x ≠ v ∧ G.Adj x u then ca (G.degree u) / Real.sqrt (G.degree v) else 0)
      + (if x = v ∧ y ≠ u ∧ G.Adj v y then ca (G.degree v) / Real.sqrt (G.degree u) else 0)
      + (if y = v ∧ x ≠ u ∧ G.Adj x v then ca (G.degree v) / Real.sqrt (G.degree u) else 0) := by
  have huv : u ≠ v := h.ne
  have du := del_degree_u G u v h
  have dv := del_degree_v G u v h
  have cu : ((del G u v).degree u : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [← du]; push_cast; ring
  have cv : ((del G u v).degree v : ℝ) = (G.degree v : ℝ) - 1 := by
    rw [← dv]; push_cast; ring
  have a2 : (2 : ℝ) ≤ G.degree u := by exact_mod_cast hdu
  have b2 : (2 : ℝ) ≤ G.degree v := by exact_mod_cast hdv
  unfold T
  by_cases hxu : x = u
  · subst hxu
    by_cases hyv : y = v
    · subst hyv
      simp [del_adj, h, huv, huv.symm]
    · by_cases hadj : G.Adj x y
      · have hyx : y ≠ x := hadj.ne.symm
        have dy := del_degree_other G x v y hyx hyv
        have hd' : (del G x v).Adj x y := by
          rw [del_adj]; exact ⟨hadj, fun e => hyv (Sym2.congr_right.mp e)⟩
        simp only [hd', hadj, ite_true, hyv, huv, hyx, false_and, and_false, or_false,
          false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
        rw [dy, cu]
        exact step_bound _ _ _ a2 (by linarith) (by exact_mod_cast hu y hadj hyv)
      · have hd' : ¬ (del G x v).Adj x y := fun e => hadj ((del_adj G x v x y).mp e).1
        simp [hd', hadj, hyv, huv]
  · by_cases hxv : x = v
    · subst hxv
      by_cases hyu : y = u
      · subst hyu
        simp [del_adj, h.symm, huv, huv.symm, hxu]
        apply le_of_eq; ring
      · by_cases hadj : G.Adj x y
        · have hyx : y ≠ x := hadj.ne.symm
          have dy := del_degree_other G u x y hyu hyx
          have hd' : (del G u x).Adj x y := by
            rw [del_adj]; refine ⟨hadj, fun e => hyu ?_⟩
            rw [Sym2.eq_swap (a := u)] at e; exact Sym2.congr_right.mp e
          simp only [hd', hadj, ite_true, hyu, hxu, hyx, false_and, and_false, or_false,
            false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
          rw [dy, cv]
          exact step_bound _ _ _ b2 (by linarith) (by exact_mod_cast hv y hadj hyu)
        · have hd' : ¬ (del G u x).Adj x y := fun e => hadj ((del_adj G u x x y).mp e).1
          simp [hd', hadj, hyu, hxu]
    · have dx := del_degree_other G u v x hxu hxv
      by_cases hyu : y = u
      · subst hyu
        by_cases hadj : G.Adj x y
        · have hd' : (del G y v).Adj x y := by
            rw [del_adj]; refine ⟨hadj, fun e => ?_⟩
            rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxu h1
            · exact hxv h1
          simp only [hd', hadj, ite_true, hxu, hxv, huv, false_and, and_false, or_false,
            false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
          rw [dx, cu]
          exact step_bound' _ _ _ a2 (by linarith) (by exact_mod_cast hu x hadj.symm hxv)
        · have hd' : ¬ (del G y v).Adj x y := fun e => hadj ((del_adj G y v x y).mp e).1
          simp [hd', hadj, hxu, hxv, huv, huv.symm]
      · by_cases hyv : y = v
        · subst hyv
          by_cases hadj : G.Adj x y
          · have hd' : (del G u y).Adj x y := by
              rw [del_adj]; refine ⟨hadj, fun e => ?_⟩
              rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxu h1
              · exact hxv h1
            simp only [hd', hadj, ite_true, hxu, hxv, hyu, false_and, and_false, or_false,
              false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
            rw [dx, cv]
            exact step_bound' _ _ _ b2 (by linarith) (by exact_mod_cast hv x hadj.symm hxu)
          · have hd' : ¬ (del G u y).Adj x y := fun e => hadj ((del_adj G u y x y).mp e).1
            simp [hd', hadj, hxu, hxv, huv, huv.symm]
        · have dy := del_degree_other G u v y hyu hyv
          have hiff : (del G u v).Adj x y ↔ G.Adj x y := by
            rw [del_adj]; constructor
            · exact fun e => e.1
            · intro e; refine ⟨e, fun e2 => ?_⟩
              rcases Sym2.eq_iff.mp e2 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxu h1
              · exact hxv h1
          simp only [hiff, dx, dy, hxu, hxv, hyu, hyv, false_and, and_false, or_false,
            false_or, ite_false, sub_self, add_zero, le_refl]

end


lemma sum_ind_x (u : V) (P : V → Prop) [DecidablePred P] (K : ℝ) :
    ∑ x, ∑ y, (if x = u ∧ P y then K else 0) = (#(univ.filter P) : ℝ) * K := by
  simp only [ite_and]
  rw [Finset.sum_eq_single u]
  · simp [Finset.sum_ite, Finset.sum_const]
  · intro b _ hb; simp [hb]
  · simp

lemma sum_ind_y (u : V) (P : V → Prop) [DecidablePred P] (K : ℝ) :
    ∑ x, ∑ y, (if y = u ∧ P x then K else 0) = (#(univ.filter P) : ℝ) * K := by
  rw [Finset.sum_comm]; exact sum_ind_x u P K

lemma sum_ind_pair (u v : V) (huv : u ≠ v) (K : ℝ) :
    ∑ x, ∑ y, (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then K else 0) = 2 * K := by
  have : ∀ x y : V, (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then K else 0)
      = (if x = u ∧ y = v then K else 0) + (if x = v ∧ y = u then K else 0) := by
    intro x y
    by_cases h1 : x = u ∧ y = v
    · have : ¬ (x = v ∧ y = u) := fun h2 => huv (h1.1 ▸ h2.1)
      obtain ⟨rfl, rfl⟩ := h1
      simp [huv]
    · simp [h1]
  simp only [this, Finset.sum_add_distrib]
  rw [sum_ind_x u (fun y => y = v) K, sum_ind_x v (fun y => y = u) K]
  rw [Finset.filter_eq' univ v, Finset.filter_eq' univ u]
  simp; ring

section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma card_nbr_erase (u v : V) (h : G.Adj u v) :
    (#(univ.filter (fun y => y ≠ v ∧ G.Adj u y)) : ℝ) = (G.degree u : ℝ) - 1 := by
  have e : univ.filter (fun y => y ≠ v ∧ G.Adj u y) = (G.neighborFinset u).erase v := by
    ext y; simp
  rw [e, card_erase_of_mem (by simpa using h), SimpleGraph.card_neighborFinset_eq_degree]
  have : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, by simpa using h⟩
  push_cast [this]; ring

lemma card_nbr_erase' (u v : V) (h : G.Adj u v) :
    (#(univ.filter (fun x => x ≠ v ∧ G.Adj x u)) : ℝ) = (G.degree u : ℝ) - 1 := by
  rw [← card_nbr_erase G u v h]
  congr 2; ext x; simp [G.adj_comm]

/-- Lemma 2 (graph form): deleting a minimum-degree-sum-type edge strictly lowers `R`. -/
theorem randic_del_lt (u v : V) (h : G.Adj u v) (hdu : 2 ≤ G.degree u) (hdv : 2 ≤ G.degree v)
    (hu : ∀ y, G.Adj u y → y ≠ v → G.degree v ≤ G.degree y)
    (hv : ∀ y, G.Adj v y → y ≠ u → G.degree u ≤ G.degree y) :
    randic (del G u v) < randic G := by
  have huv : u ≠ v := h.ne
  rw [randic_eq, randic_eq]
  have hle : ∑ x, ∑ y, T (del G u v) x y - ∑ x, ∑ y, T G x y ≤
      2 * -(1 / Real.sqrt ((G.degree u : ℝ) * G.degree v))
      + ((G.degree u : ℝ) - 1) * (ca (G.degree u) / Real.sqrt (G.degree v))
      + ((G.degree u : ℝ) - 1) * (ca (G.degree u) / Real.sqrt (G.degree v))
      + ((G.degree v : ℝ) - 1) * (ca (G.degree v) / Real.sqrt (G.degree u))
      + ((G.degree v : ℝ) - 1) * (ca (G.degree v) / Real.sqrt (G.degree u)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x, ∑ y, ((if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then
          -(1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)) else 0)
      + (if x = u ∧ y ≠ v ∧ G.Adj u y then ca (G.degree u) / Real.sqrt (G.degree v) else 0)
      + (if y = u ∧ x ≠ v ∧ G.Adj x u then ca (G.degree u) / Real.sqrt (G.degree v) else 0)
      + (if x = v ∧ y ≠ u ∧ G.Adj v y then ca (G.degree v) / Real.sqrt (G.degree u) else 0)
      + (if y = v ∧ x ≠ u ∧ G.Adj x v then ca (G.degree v) / Real.sqrt (G.degree u) else 0)) := by
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
          exact T_pointwise G u v h hdu hdv hu hv x y
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [sum_ind_pair u v huv, sum_ind_x u (fun y => y ≠ v ∧ G.Adj u y),
            sum_ind_y u (fun x => x ≠ v ∧ G.Adj x u), sum_ind_x v (fun y => y ≠ u ∧ G.Adj v y),
            sum_ind_y v (fun x => x ≠ u ∧ G.Adj x v), card_nbr_erase G u v h,
            card_nbr_erase' G u v h, card_nbr_erase G v u h.symm, card_nbr_erase' G v u h.symm]
  have key := edge_deletion (G.degree u : ℝ) (G.degree v : ℝ)
    ((G.degree u - 1) / Real.sqrt (G.degree v)) ((G.degree v - 1) / Real.sqrt (G.degree u))
    (by exact_mod_cast hdu) (by exact_mod_cast hdv) le_rfl le_rfl
  have e1 : ((G.degree u : ℝ) - 1) * (ca (G.degree u) / Real.sqrt (G.degree v))
      = ca (G.degree u) * ((G.degree u - 1) / Real.sqrt (G.degree v)) := by ring
  have e2 : ((G.degree v : ℝ) - 1) * (ca (G.degree v) / Real.sqrt (G.degree u))
      = ca (G.degree v) * ((G.degree v - 1) / Real.sqrt (G.degree u)) := by ring
  rw [e1, e2] at hle
  unfold ca at hle
  linarith

end

end RR
