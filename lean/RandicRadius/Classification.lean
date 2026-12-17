import RandicRadius.Theorem2

/-!
# The classification: `R(G) = rad(G)` iff `G ∈ {K₁, P₂} ∪ {C_{2k}}`

Hypotheses: Ilić's theorem (`IlicStatement`) and a consequence of Besicovitch's theorem
(`BesicovitchStatement`), both published results stated explicitly.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_nbr [Nonempty V] (hc : G.Connected) (h2 : 2 ≤ Fintype.card V) (y : V) :
    ∃ t, G.Adj y t := by
  obtain ⟨x, hx⟩ : ∃ x, x ≠ y := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨p⟩ := hc y x
  cases p with
  | nil => exact absurd rfl hx
  | cons h _ => exact ⟨_, h⟩

/-- In a connected graph with at least 3 vertices, every leaf has a core neighbour. -/
lemma leaf_nbr_core [Nonempty V] (hc : G.Connected) (h3V : 3 ≤ Fintype.card V) :
    ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t := by
  intro y hy
  obtain ⟨t, hyt⟩ := exists_nbr G hc (by omega) y
  refine ⟨t, hyt, ?_⟩
  by_contra htc
  have hy1 := degree_eq_one_of_not_core G hyt.symm hy
  have ht1 := degree_eq_one_of_not_core G hyt htc
  have key : ∀ {a b : V} (p : G.Walk a b), (a = y ∨ a = t) → (b = y ∨ b = t) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rename_i a' c _ _
      intro ha
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (leaf_unique_nbr G hy1 hyt h)
      · exact Or.inl (leaf_unique_nbr G ht1 hyt.symm h)
  have hsub : (univ : Finset V) ⊆ {y, t} := by
    intro x _
    obtain ⟨p⟩ := hc y x
    rcases key p (Or.inl rfl) with rfl | rfl <;> simp
  have := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := y) (b := t)
  rw [Finset.card_univ] at this
  omega

/-- Section 7: a connected graph with a leaf, at least 3 vertices and `R(G) = rad(G)` does
not exist. -/
theorem leaf_case_impossible (ilic : IlicStatement) (hB : BesicovitchStatement) [Nonempty V]
    (hc : G.Connected) (heq : randic G = rad G) (z : V) (hz : G.degree z = 1)
    (h3V : 3 ≤ Fintype.card V) : False := by
  have hq : ∃ q : ℚ, randic G = q := ⟨rad G, by rw [heq]; push_cast; rfl⟩
  have hsqall := degrees_square G hB hc hq z hz
  have hsq : ∀ u, IsCore G u → ∃ m : ℕ, G.degree u = m ^ 2 := by
    intro u _
    obtain ⟨r, hr⟩ := hsqall u
    exact ⟨r, by rw [hr, sq]⟩
  have h4 : ∀ u, IsCore G u → 4 ≤ G.degree u := by
    intro u hu
    obtain ⟨r, hr⟩ := hsqall u
    have h2 : 2 ≤ G.degree u := hu
    rw [hr] at h2 ⊢
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r <;> omega
    · nlinarith
  have hleafnbr := leaf_nbr_core G hc h3V
  have hleaf : ∀ u, IsCore G u → leafCnt G u ≤ 1 := fun u hu =>
    leaf_unique G ilic hc heq (h4 u hu)
  have h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card := by
    intro u hu
    have := card_coreNbr_add G u
    have := h4 u hu
    have := hleaf u hu
    omega
  have hbr : ∀ u v, IsCore G u → IsCore G v → G.Adj u v → (del G u v).Connected :=
    fun u v hu hv h => no_bridge' G ilic hc heq u v (by have := h4 u hu; omega)
      (by have := h4 v hv; omega) h
  have hznc : ¬ IsCore G z := by unfold IsCore; omega
  have hcore : ∃ u, IsCore G u := by
    obtain ⟨t, -, ht⟩ := hleafnbr z hznc
    exact ⟨t, ht⟩
  have hRF := core_RF G ilic hc heq hcore h3 hleafnbr
  have hleafcrit : ∀ z, G.degree z = 1 → ∀ _ : Nonempty {x // x ∈ univ.erase z},
      rad (subG (vdel G z) (univ.erase z)) < rad G := by
    intro z' hz'
    have hz'nc : ¬ IsCore G z' := by unfold IsCore; omega
    obtain ⟨t, hzt, htc⟩ := hleafnbr z' hz'nc
    exact leaf_crit G ilic hc heq hz' hzt (h4 t htc)
  have h18 : ∀ u, IsCore G u → G.degree u = 4 → leafCnt G u = 1 := by
    intro u hu hu4
    have := lemma18 ilic G hc heq u hu hu4 h4 h3 hbr hleafnbr hleafcrit
    have := hleaf u hu
    omega
  exact section7_assembled ilic G hc heq hcore hsq h4 hleaf hleafnbr h3 hbr hRF h18

/-- `R` of a 2-regular graph is half its order. -/
lemma randic_two_regular (h2 : ∀ v, G.degree v = 2) : randic G = Fintype.card V / 2 := by
  unfold randic
  have : ∀ x : V, (∑ y, if G.Adj x y then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0)
      = 1 := by
    intro x
    have e : ∀ y, (if G.Adj x y then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0)
        = if G.Adj x y then (1 / 2 : ℝ) else 0 := by
      intro y
      split_ifs
      · rw [h2 x, h2 y]; push_cast
        rw [show ((2 : ℝ) * 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · rfl
    rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.sum_filter, Finset.sum_const]
    have : (univ.filter (fun y => G.Adj x y)).card = 2 := by
      rw [← h2 x, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext y; simp
    rw [this]; norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_const, Finset.card_univ]
  simp; ring

/-- **Classification.** Assuming Ilić's theorem and Besicovitch's theorem, a connected graph
with `R(G) = rad(G)` has at most two vertices (`K₁`, `P₂`) or is 2-regular of even order
(an even cycle). -/
theorem classification (ilic : IlicStatement) (hB : BesicovitchStatement) [Nonempty V]
    (hc : G.Connected) (heq : randic G = rad G) :
    Fintype.card V ≤ 2 ∨ ((∀ v, G.degree v = 2) ∧ Even (Fintype.card V)) := by
  by_cases hV : Fintype.card V ≤ 2
  · exact Or.inl hV
  right
  have hδ : ∀ v, 2 ≤ G.degree v := by
    intro v
    by_contra hv
    push Not at hv
    obtain ⟨t, hvt⟩ := exists_nbr G hc (by omega) v
    have := one_le_degree_of_adj G v t hvt
    exact leaf_case_impossible G ilic hB hc heq v (by omega) (by omega)
  have h2 := main_delta_two G ilic hc hδ heq
  refine ⟨h2, ?_⟩
  have hR := randic_two_regular G h2
  rw [heq] at hR
  have : Fintype.card V = 2 * rad G := by
    have : (Fintype.card V : ℝ) = 2 * rad G := by linarith
    exact_mod_cast this
  exact ⟨rad G, by omega⟩

end

end RR
