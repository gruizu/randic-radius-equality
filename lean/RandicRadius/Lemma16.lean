import RandicRadius.Section7Graph

/-!
# Lemma 16 (leaf budget), graph level

`Fd` is `G` with every edge at a leaf removed (the core `F` plus isolated leaves; isolated
vertices do not contribute to `R`). We show `R(G) - R(Fd) ≥ (2/3) Σ_{s ∈ S} a_s^{-1/2}`
when core degrees are `≥ 4` and every core vertex keeps core degree `≥ 3`. Combined with
`R(G) - R(F) < 1` (Theorem 2) this gives the budget `Σ_S a_s^{-1/2} < 3/2`.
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

/-- The core with the leaves kept as isolated vertices. -/
def coreGraph : SimpleGraph V where
  Adj x y := G.Adj x y ∧ IsCore G x ∧ IsCore G y
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance : DecidableRel (coreGraph G).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ IsCore G x ∧ IsCore G y))

lemma coreGraph_adj (x y : V) : (coreGraph G).Adj x y ↔ G.Adj x y ∧ IsCore G x ∧ IsCore G y :=
  Iff.rfl

lemma coreGraph_degree (x : V) (hx : IsCore G x) : (coreGraph G).degree x = (coreNbr G x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y
  simp only [SimpleGraph.mem_neighborFinset, coreGraph_adj, coreNbr, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx, h.2⟩⟩

lemma charge (a a' b b' c : ℝ) (ha : a ≤ a') (hb : b ≤ b') (hb' : b' ≤ c) (hac : a ≤ c) :
    a' * b' - a * b ≤ c * (a' - a) + c * (b' - b) := by
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  rw [e]
  have h1 : (a' - a) * b' ≤ (a' - a) * c := mul_le_mul_of_nonneg_left hb' (by linarith)
  have h2 : a * (b' - b) ≤ c * (b' - b) := mul_le_mul_of_nonneg_right hac (by linarith)
  linarith

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pointwise charging bound for `T` when passing from `G` to its core. -/
lemma T_core_pointwise (h4 : ∀ u, IsCore G u → 4 ≤ G.degree u)
    (h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card) (x y : V) :
    T (coreGraph G) x y - T G x y ≤
      (if G.Adj x y ∧ IsCore G x ∧ IsCore G y then
          1 / Real.sqrt 3 * (1 / Real.sqrt (coreNbr G x).card - 1 / Real.sqrt (G.degree x))
          + 1 / Real.sqrt 3 * (1 / Real.sqrt (coreNbr G y).card - 1 / Real.sqrt (G.degree y))
        else 0)
      - (if G.Adj x y ∧ ¬ (IsCore G x ∧ IsCore G y) then
          1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0) := by
  unfold T
  by_cases hadj : G.Adj x y
  · by_cases hcc : IsCore G x ∧ IsCore G y
    · have hca : (coreGraph G).Adj x y := ⟨hadj, hcc⟩
      rw [if_pos hca, if_pos hadj, if_pos ⟨hadj, hcc⟩, if_neg (fun h => h.2 hcc),
        coreGraph_degree G x hcc.1, coreGraph_degree G y hcc.2]
      have cxle : (coreNbr G x).card ≤ G.degree x := by have := card_coreNbr_add G x; omega
      have cyle : (coreNbr G y).card ≤ G.degree y := by have := card_coreNbr_add G y; omega
      have cx3 : (3 : ℝ) ≤ (coreNbr G x).card := by exact_mod_cast h3 x hcc.1
      have cy3 : (3 : ℝ) ≤ (coreNbr G y).card := by exact_mod_cast h3 y hcc.2
      have ax4 : (4 : ℝ) ≤ G.degree x := by exact_mod_cast h4 x hcc.1
      have cxa : ((coreNbr G x).card : ℝ) ≤ G.degree x := by exact_mod_cast cxle
      have cya : ((coreNbr G y).card : ℝ) ≤ G.degree y := by exact_mod_cast cyle
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← one_div_mul_one_div,
        ← one_div_mul_one_div]
      have hmono : ∀ p q : ℝ, 0 < p → p ≤ q → 1 / Real.sqrt q ≤ 1 / Real.sqrt p := by
        intro p q hp hpq
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hpq)
      have := charge (1 / Real.sqrt (G.degree x)) (1 / Real.sqrt (coreNbr G x).card)
        (1 / Real.sqrt (G.degree y)) (1 / Real.sqrt (coreNbr G y).card) (1 / Real.sqrt 3)
        (hmono _ _ (by linarith) cxa) (hmono _ _ (by linarith) cya)
        (hmono _ _ (by norm_num) cy3) (hmono _ _ (by norm_num) (by linarith))
      linarith
    · have hca : ¬ (coreGraph G).Adj x y := fun h => hcc h.2
      rw [if_neg hca, if_pos hadj, if_neg (fun h => hcc h.2), if_pos ⟨hadj, hcc⟩]

  · have hca : ¬ (coreGraph G).Adj x y := fun h => hadj h.1
    rw [if_neg hca, if_neg hadj, if_neg (fun h => hadj h.1), if_neg (fun h => hadj h.1)]

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_core_row (g : V → ℝ) :
    ∑ x, ∑ y, (if G.Adj x y ∧ IsCore G x ∧ IsCore G y then g x else 0)
      = ∑ x ∈ univ.filter (IsCore G), ((coreNbr G x).card : ℝ) * g x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : IsCore G x
  · rw [if_pos hx, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e : (univ.filter fun y => G.Adj x y ∧ IsCore G x ∧ IsCore G y) = coreNbr G x := by
      ext y; simp [coreNbr, hx]
    rw [e]
  · rw [if_neg hx]; simp [hx]

lemma sum_core_col (g : V → ℝ) :
    ∑ x, ∑ y, (if G.Adj x y ∧ IsCore G x ∧ IsCore G y then g y else 0)
      = ∑ x ∈ univ.filter (IsCore G), ((coreNbr G x).card : ℝ) * g x := by
  rw [Finset.sum_comm, ← sum_core_row G g]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  have : (G.Adj y x ∧ IsCore G y ∧ IsCore G x) ↔ (G.Adj x y ∧ IsCore G x ∧ IsCore G y) :=
    ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  simp only [this]

lemma sum_leaf_row (g : V → ℝ) :
    ∑ x, ∑ y, (if IsCore G x ∧ G.Adj x y ∧ ¬ IsCore G y then g x else 0)
      = ∑ x ∈ univ.filter (IsCore G), (leafCnt G x : ℝ) * g x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : IsCore G x
  · rw [if_pos hx, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e : (univ.filter fun y => IsCore G x ∧ G.Adj x y ∧ ¬ IsCore G y)
        = (G.neighborFinset x).filter (fun y => ¬ IsCore G y) := by
      ext y; simp [hx]
    rw [e]; rfl
  · rw [if_neg hx]; simp [hx]

lemma degree_eq_one_of_not_core {x y : V} (h : G.Adj x y) (hy : ¬ IsCore G y) : G.degree y = 1 := by
  have := one_le_degree_of_adj G y x h.symm
  unfold IsCore at hy; omega

/-- Lemma 16, graph level: `R(F) + (2/3) Σ_{s ∈ S} a_s^{-1/2} ≤ R(G)`. -/
theorem leaf_budget_core (h4 : ∀ u, IsCore G u → 4 ≤ G.degree u)
    (h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card)
    (hleaf : ∀ u, IsCore G u → leafCnt G u ≤ 1) :
    randic (coreGraph G) + 2 / 3 * ∑ u ∈ univ.filter (IsCore G),
      (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) ≤ randic G := by
  set c := 1 / Real.sqrt 3 with hc
  set α' : V → ℝ := fun x => 1 / Real.sqrt (coreNbr G x).card with hα'
  set α : V → ℝ := fun x => 1 / Real.sqrt (G.degree x) with hα
  have hpt := fun x y => T_core_pointwise G h4 h3 x y
  -- lower bound for the subtracted leaf part
  have hB : ∀ x y : V, (if IsCore G x ∧ G.Adj x y ∧ ¬ IsCore G y then α x else 0)
      + (if IsCore G y ∧ G.Adj y x ∧ ¬ IsCore G x then α y else 0)
      ≤ (if G.Adj x y ∧ ¬ (IsCore G x ∧ IsCore G y) then
          1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0) := by
    intro x y
    by_cases h1 : IsCore G x ∧ G.Adj x y ∧ ¬ IsCore G y
    · have h2 : ¬ (IsCore G y ∧ G.Adj y x ∧ ¬ IsCore G x) := fun h => h1.2.2 h.1
      rw [if_pos h1, if_neg h2, if_pos ⟨h1.2.1, fun h => h1.2.2 h.2⟩,
        degree_eq_one_of_not_core G h1.2.1 h1.2.2]
      simp [hα]
    · by_cases h2 : IsCore G y ∧ G.Adj y x ∧ ¬ IsCore G x
      · rw [if_neg h1, if_pos h2, if_pos ⟨h2.2.1.symm, fun h => h2.2.2 h.1⟩,
          degree_eq_one_of_not_core G h2.2.1 h2.2.2]
        simp [hα]
      · rw [if_neg h1, if_neg h2, add_zero]; split_ifs <;> positivity
  have hsplit : ∀ x y : V, (if G.Adj x y ∧ IsCore G x ∧ IsCore G y then
        c * (α' x - α x) + c * (α' y - α y) else 0)
      = (if G.Adj x y ∧ IsCore G x ∧ IsCore G y then c * (α' x - α x) else 0)
        + (if G.Adj x y ∧ IsCore G x ∧ IsCore G y then c * (α' y - α y) else 0) := by
    intro x y; split_ifs <;> simp
  have hsum : ∑ x, ∑ y, T (coreGraph G) x y - ∑ x, ∑ y, T G x y ≤
      2 * ∑ x ∈ univ.filter (IsCore G), ((coreNbr G x).card : ℝ) * (c * (α' x - α x))
      - 2 * ∑ x ∈ univ.filter (IsCore G), (leafCnt G x : ℝ) * α x := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x, ∑ y, ((if G.Adj x y ∧ IsCore G x ∧ IsCore G y then
            c * (α' x - α x) + c * (α' y - α y) else 0)
          - ((if IsCore G x ∧ G.Adj x y ∧ ¬ IsCore G y then α x else 0)
            + (if IsCore G y ∧ G.Adj y x ∧ ¬ IsCore G x then α y else 0))) := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
          have := hpt x y; have := hB x y
          simp only [hα, hα', hc] at *
          linarith
      _ = _ := by
          simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [sum_core_row G (fun x => c * (α' x - α x)),
            sum_core_col G (fun x => c * (α' x - α x)), sum_leaf_row G α]
          rw [Finset.sum_comm (f := fun x y => if IsCore G y ∧ G.Adj y x ∧ ¬ IsCore G x then α y else 0),
            sum_leaf_row G α]
          ring
  -- per-vertex estimate
  have hv : ∀ x ∈ univ.filter (IsCore G),
      ((coreNbr G x).card : ℝ) * (c * (α' x - α x)) - (leafCnt G x : ℝ) * α x
        ≤ -(2 / 3) * ((leafCnt G x : ℝ) * α x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hadd := card_coreNbr_add G x
    have ha4 : (4 : ℝ) ≤ G.degree x := by exact_mod_cast h4 x hx
    have hαpos : 0 < α x := by simp only [hα]; positivity
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hleaf x hx) with h0 | h1
    · have : (coreNbr G x).card = G.degree x := by omega
      simp only [hα', hα, this, h0]; simp
    · have hcard : ((coreNbr G x).card : ℝ) = G.degree x - 1 := by
        have : (coreNbr G x).card + 1 = G.degree x := by omega
        have : ((coreNbr G x).card : ℝ) + 1 = G.degree x := by exact_mod_cast this
        linarith
      have hdiff : α' x - α x = ca (G.degree x) := by
        simp only [hα', hα, hcard]; unfold ca; rfl
      rw [hcard, hdiff, h1]
      have hF := ca_mul_pred (G.degree x) (by linarith)
      set f := Real.sqrt ((G.degree x : ℝ) * (G.degree x - 1)) - (G.degree x - 1) with hf
      have hf2 : f < 1 / 2 := by
        have := f_lt_half_sub (G.degree x) (by linarith)
        have : 0 < 1 / (8 * (G.degree x : ℝ)) := by positivity
        linarith
      have hstep := leaf_budget_step f hf2
      have hcf : c * f < 1 / 3 := by
        simp only [hc]; rw [one_div_mul_eq_div]; linarith
      have e : ((G.degree x : ℝ) - 1) * (c * ca (G.degree x)) = c * f * α x := by
        rw [show ((G.degree x : ℝ) - 1) * (c * ca (G.degree x)) = c * (ca (G.degree x) * (G.degree x - 1))
          by ring, hF]
        simp only [hα]; ring
      rw [e]
      push_cast
      nlinarith
  have hfin := Finset.sum_le_sum hv
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hfin
  rw [randic_eq, randic_eq]
  simp only [hα] at hfin hsum ⊢
  linarith

end

end RR
