import RandicRadius.Lemma21
import RandicRadius.Lemma16

/-!
# Section 7 assembled

From the conclusions of Theorem 2 in the case with leaves (stated as explicit hypotheses
below) and Lemma 18, together with Ilić's theorem, an equality graph with a leaf leads to a
contradiction. Everything else in Section 7 (Lemmas 15, 16, 19, 20, 21 and the final case
analysis) is proved in Lean.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

theorem section7_assembled (ilic : IlicStatement) [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (heq : randic G = rad G)
    -- conclusions of Theorem 2 (case with leaves)
    (hcore : ∃ u, IsCore G u)
    (hsq : ∀ u, IsCore G u → ∃ m : ℕ, G.degree u = m ^ 2)
    (h4 : ∀ u, IsCore G u → 4 ≤ G.degree u)
    (hleaf : ∀ u, IsCore G u → leafCnt G u ≤ 1)
    (hleafnbr : ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t)
    (h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card)
    (hbr : ∀ u v, IsCore G u → IsCore G v → G.Adj u v → (del G u v).Connected)
    (hRF : randic G - randic (coreGraph G) < 1)
    -- Lemma 18
    (h18 : ∀ u, IsCore G u → G.degree u = 4 → leafCnt G u = 1) : False := by
  set C := univ.filter (IsCore G) with hC
  -- Lemma 15 on every core edge
  have hA : ∀ u ∈ C, ∀ v ∈ coreNbr G u, 0 ≤ Aedge G u v := by
    intro u hu v hv
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    unfold coreNbr at hv
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
    have hne : ¬ IsEvenPath (del G u v) := by
      apply not_evenPath_of_degree _ u
      have := del_degree_u G u v hv.1
      have := h4 u hu
      omega
    have := lemma15 ilic G u v heq (hbr u v hu hv.2 hv.1) hne
    unfold Aedge; linarith
  -- Lemma 16: the leaf budget
  have hL := leaf_budget_core G h4 h3 hleaf
  rw [← hC] at hL
  have hbud : ∑ u ∈ C, (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) < 3 / 2 := by linarith
  have hb : ∑ u ∈ C, (leafCnt G u : ℝ) / G.degree u < 1 := by
    have hle : ∀ u ∈ C, (leafCnt G u : ℝ) / G.degree u
        ≤ 1 / 2 * ((leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u))) := by
      intro u hu
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have ha : (4 : ℝ) ≤ G.degree u := by exact_mod_cast h4 u hu
      have hs : 2 ≤ Real.sqrt (G.degree u) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt ha
      have hs2 : Real.sqrt (G.degree u) ^ 2 = G.degree u := Real.sq_sqrt (by linarith)
      have hl : (0 : ℝ) ≤ leafCnt G u := by positivity
      calc (leafCnt G u : ℝ) / G.degree u
          = (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) * (1 / Real.sqrt (G.degree u)) := by
            rw [mul_assoc, one_div_mul_one_div, ← pow_two, hs2, mul_one_div]
        _ ≤ (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le two_pos hs) (by positivity)
        _ = _ := by ring
    have := Finset.sum_le_sum hle
    rw [← Finset.mul_sum] at this
    linarith
  -- Lemma 19
  have hT : Tsum G < 6 := T_lt_six G hA hleaf hbud
  -- a vertex of maximum degree
  obtain ⟨x0, -, hx0max⟩ := (univ : Finset V).exists_max_image (fun v => G.degree v) univ_nonempty
  obtain ⟨u1, hu1⟩ := hcore
  have hx0core : IsCore G x0 := by
    unfold IsCore; have := hx0max u1 (Finset.mem_univ _); have := h4 u1 hu1; omega
  set D : ℝ := (G.degree x0 : ℝ) with hDdef
  have hD : ∀ v, (G.degree v : ℝ) ≤ D := fun v => by
    simp only [hDdef]; exact_mod_cast hx0max v (Finset.mem_univ _)
  -- vertices of degree < 9 have degree 4, hence are supports; at most two of them
  have h9 : (C.filter (fun u => G.degree u < 9)).card ≤ 2 := by
    set E := C.filter (fun u => G.degree u < 9) with hE
    have hE4 : ∀ u ∈ E, G.degree u = 4 := by
      intro u hu
      simp only [hE, hC, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨m, hm⟩ := hsq u hu.1
      have := h4 u hu.1
      have hm2 : m = 2 := by
        rcases Nat.lt_or_ge m 3 with h | h
        · interval_cases m <;> simp_all
        · have : 9 ≤ m ^ 2 := by nlinarith
          omega
      rw [hm, hm2]; norm_num
    have hterm : ∀ u ∈ E, (1 / 2 : ℝ) = (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) := by
      intro u hu
      have hu' := hu
      simp only [hE, hC, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      rw [h18 u hu'.1 (hE4 u hu), hE4 u hu]
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hsub : E ⊆ C := Finset.filter_subset _ _
    have hle : ∑ u ∈ E, (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u))
        ≤ ∑ u ∈ C, (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [← Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hle
    have : (E.card : ℝ) < 3 := by linarith
    have : E.card < 3 := by exact_mod_cast this
    omega
  -- N ≥ 4 and Δ ≥ 9
  have hN4 : 4 ≤ C.card := by
    have hsub : insert u1 (coreNbr G u1) ⊆ C := by
      intro y hy
      rw [Finset.mem_insert] at hy
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy with rfl | hy
      · exact hu1
      · unfold coreNbr at hy; rw [Finset.mem_filter] at hy; exact hy.2
    have hnot : u1 ∉ coreNbr G u1 := by unfold coreNbr; simp
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    have := h3 u1 hu1
    omega
  have hD9 : (9 : ℝ) ≤ D := by
    by_contra hlt
    push Not at hlt
    have hall : C.filter (fun u => G.degree u < 9) = C := by
      apply Finset.filter_true_of_mem
      intro u _
      have := hD u
      have : (G.degree u : ℝ) < 9 := by linarith
      exact_mod_cast this
    have : C.card ≤ 2 := by rw [← hall]; exact h9
    omega
  -- Lemma 20
  have hO1 := order_bound G D hD hT hb (le_trans (by norm_num) hN4)
  have hO2 := order_bound2 G D hD h4 h9
  rw [← hC] at hO1 hO2
  -- Lemma 21
  obtain ⟨ℓ, k, hP1, hP2, hk, hrad⟩ := packing G hc x0 hx0core h4 hleaf h9 hleafnbr
  rw [← hC] at hP1 hP2
  -- final contradiction
  set x := Real.sqrt D with hx
  have hx2 : x ^ 2 = D := Real.sq_sqrt (by linarith)
  have hx3 : 3 ≤ x := by
    rw [hx, show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hD9
  have hr : randic G ≤ 3 * k + 3 := by rw [heq]; exact_mod_cast hrad
  have hP1' : x ^ 2 + 4 * ℓ ≤ (C.card : ℝ) := by rw [hx2, hDdef]; exact_mod_cast hP1
  have hP2' : x ^ 2 + 9 * ℓ - 10 ≤ (C.card : ℝ) := by
    rw [hx2, hDdef]
    have : ((G.degree x0 + 9 * ℓ : ℕ) : ℝ) ≤ ((C.card + 10 : ℕ) : ℝ) := by exact_mod_cast hP2
    push_cast at this; linarith
  exact section7_final_idx (C.card) (randic G) x ℓ k hx3 (by rw [hx2]; exact hO1) hO2 hP1' hP2'
    hk hr

end RR
