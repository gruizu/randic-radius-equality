import RandicRadius.Lemma18
import RandicRadius.Assembly
import RandicRadius.BridgeLeaf
import RandicRadius.Squares

/-!
# Theorem 2 (case with leaves): the structural facts used in Section 7
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

lemma randic_congr {H1 H2 : SimpleGraph V} [DecidableRel H1.Adj] [DecidableRel H2.Adj]
    (h : H1 = H2) : randic H1 = randic H2 := by
  subst h; congr

section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma vdel_leaf_eq {z s : V} (hz : G.degree z = 1) (hzs : G.Adj z s) : vdel G z = del G s z := by
  ext x y
  rw [vdel_adj, del_adj]
  constructor
  · rintro ⟨h, hx, hy⟩
    refine ⟨h, fun e => ?_⟩
    rcases Sym2.eq_iff.mp e with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hy rfl
    · exact hx rfl
  · rintro ⟨h, hne⟩
    refine ⟨h, fun hx => ?_, fun hy => ?_⟩
    · subst hx
      have := leaf_unique_nbr G hz hzs h
      subst this; exact hne Sym2.eq_swap
    · subst hy
      have := leaf_unique_nbr G hz hzs h.symm
      subst this; exact hne rfl

/-- Lemma 3 (leaf deletion): deleting a leaf whose neighbour has degree `≥ 2` lowers `R`. -/
theorem randic_leaf_lt {z s : V} (hz : G.degree z = 1) (hzs : G.Adj z s) (hs : 2 ≤ G.degree s) :
    randic (vdel G z) < randic G := by
  rw [randic_congr (vdel_leaf_eq G hz hzs), randic_del_eq G s z hzs.symm]
  have h0 : nbrSum G z s = 0 := by
    unfold nbrSum
    apply Finset.sum_eq_zero
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact absurd (leaf_unique_nbr G hz hzs hy.2) hy.1
  have hle : nbrSum G s z ≤ (G.degree s : ℝ) - 1 := by
    unfold nbrSum
    rw [← card_nbr_erase G s z hzs.symm]
    have : ∀ y ∈ univ.filter (fun y => y ≠ z ∧ G.Adj s y), 1 / Real.sqrt (G.degree y) ≤ (1 : ℝ) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 : (1 : ℝ) ≤ G.degree y := by exact_mod_cast one_le_degree_of_adj G y s hy.2.symm
      rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt h1
    simpa using Finset.sum_le_sum this
  set a : ℝ := (G.degree s : ℝ) with ha
  have ha2 : (2 : ℝ) ≤ a := by rw [ha]; exact_mod_cast hs
  have hca := ca_nonneg a ha2
  have hcm := ca_mul_pred a (by linarith)
  have hf := f_lt_half_sub a (by linarith)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have hz1 : ((G.degree z : ℕ) : ℝ) = 1 := by rw [hz]; norm_num
  rw [h0, hz1, mul_one, mul_zero, add_zero]
  have h8 : 0 < 1 / (8 * a) := by positivity
  have hfa : ca a * nbrSum G s z ≤ ca a * (a - 1) := mul_le_mul_of_nonneg_left hle hca
  have : ca a * (a - 1) < 1 / Real.sqrt a := by
    rw [hcm]
    have : Real.sqrt (a * (a - 1)) - (a - 1) < 1 := by linarith
    have hp : 0 < 1 / Real.sqrt a := by positivity
    nlinarith
  linarith


lemma leaf_del_reach [Nonempty V] (hc : G.Connected) {z : V} (hz : G.degree z = 1) (x y : V)
    (hx : x ≠ z) (hy : y ≠ z) : (vdel G z).Reachable x y := by
  have hi := hc.induce_compl_singleton_of_degree_eq_one hz
  let f : G.induce {z}ᶜ →g vdel G z :=
    { toFun := fun a => a.1
      map_rel' := fun {a b} h => ⟨h, a.2, b.2⟩ }
  exact (hi.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f

/-- Lemma 6 (first part): in an equality graph, deleting a leaf whose neighbour has degree
`≥ 4` lowers the radius. -/
theorem leaf_crit (ilic : IlicStatement) [Nonempty V] (hc : G.Connected) (heq : randic G = rad G)
    {z s : V} (hz : G.degree z = 1) (hzs : G.Adj z s) (hs4 : 4 ≤ G.degree s) :
    ∀ _ : Nonempty {x // x ∈ univ.erase z}, rad (subG (vdel G z) (univ.erase z)) < rad G := by
  intro _
  have hsz : s ≠ z := fun h => G.loopless.irrefl s (h ▸ hzs.symm)
  have hS : ∀ x y, (vdel G z).Adj x y → x ∈ (univ.erase z) ∧ y ∈ (univ.erase z) := by
    intro x y h
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨h.2.1, h.2.2⟩
  have hS' : ∀ x y, (vdel G z).Adj x y → y ∈ (univ.erase z) := fun x y h => (hS x y h).2
  have hsS : s ∈ (univ.erase z) := by simp [hsz]
  have hH'c : (subG (vdel G z) (univ.erase z)).Connected := by
    refine connected_subG hS' ⟨s, hsS⟩ (fun x hx y hy => leaf_del_reach G hc hz x y ?_ ?_)
    · simpa using hx
    · simpa using hy
  have hdeg_s : 3 ≤ (subG (vdel G z) (univ.erase z)).degree ⟨s, hsS⟩ := by
    rw [subG_degree hS']
    change 3 ≤ (vdel G z).degree s
    have := vdel_degree G z s hsz
    rw [if_pos hzs.symm] at this
    omega
  have hIl := ilic {x // x ∈ (univ.erase z)} (subG (vdel G z) (univ.erase z)) hH'c
    (not_evenPath_of_degree _ _ hdeg_s)
  rw [randic_subG hS] at hIl
  have hlt := randic_leaf_lt G hz hzs (by omega)
  have : (rad (subG (vdel G z) (univ.erase z)) : ℝ) < rad G := by linarith
  exact_mod_cast this


/-- Lemma 6 (second part): in an equality graph no two leaves share their neighbour. -/
theorem leaf_unique (ilic : IlicStatement) [Nonempty V] (hc : G.Connected) (heq : randic G = rad G)
    {s : V} (hs4 : 4 ≤ G.degree s) : leafCnt G s ≤ 1 := by
  by_contra h
  push Not at h
  unfold leafCnt at h
  obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp h
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz hw
  have hz1 := degree_eq_one_of_not_core G hz.1 hz.2
  have hw1 := degree_eq_one_of_not_core G hw.1 hw.2
  have hzs : G.Adj z s := hz.1.symm
  have hws : G.Adj w s := hw.1.symm
  have hsz : s ≠ z := fun h => G.loopless.irrefl s (h ▸ hz.1)
  obtain ⟨t, ht⟩ : (((G.neighborFinset s).erase z).erase w).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset s) (a := z)
    have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset s).erase z) (a := w)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
  obtain ⟨htw, htz, hst⟩ := ht
  have hds : ∀ y, G.Adj s y → G.dist s y = 1 := fun y hy => SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have hne : (univ.erase z).Nonempty := ⟨s, by simp [hsz]⟩
  have hecc : ∀ x, x ≠ z → ∃ y, y ≠ z ∧ ecc G x ≤ G.dist x y := by
    intro x hx
    obtain ⟨y', hy'⟩ := exists_dist_eq_ecc G x
    by_cases hy'z : y' = z
    · subst hy'z
      by_cases hxw : x = w
      · subst hxw
        refine ⟨t, htz, ?_⟩
        have e1 := leaf_dist G hc hw1 hws y' hzw
        have e2 := leaf_dist G hc hw1 hws t htw
        have e3 := hds y' hz.1
        have e4 := hds t hst
        omega
      · refine ⟨w, fun h => hzw h.symm, ?_⟩
        have e1 := leaf_dist G hc hz1 hzs x hx
        have e2 := leaf_dist G hc hw1 hws x hxw
        have c1 : G.dist x y' = G.dist y' x := SimpleGraph.dist_comm
        have c2 : G.dist x w = G.dist w x := SimpleGraph.dist_comm
        omega
    · exact ⟨y', hy'z, hy'.ge⟩
  obtain ⟨inst, hle⟩ := rad_le_rad_leafdel G hc z s hz1 hzs hne hecc
  have := leaf_crit G ilic hc heq hz1 hzs (by have := hs4; omega) inst
  omega


lemma coreGraph_le : coreGraph G ≤ G := fun x y h => h.1

lemma core_reach (hc : G.Connected) : ∀ n x y, G.dist x y = n → IsCore G x → IsCore G y →
    (coreGraph G).Reachable x y := by
  intro n
  induction n with
  | zero =>
    intro x y h _ _
    rw [SimpleGraph.Reachable.dist_eq_zero_iff (hc x y)] at h
    subst h; exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro x y h hx hy
    obtain ⟨x', hxx', hx'⟩ := exists_adj_dist_pred G hc x y n h
    have hx'c : IsCore G x' := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, SimpleGraph.Reachable.dist_eq_zero_iff (hc x' y)] at hx'
        rw [hx']; exact hy
      · exact interior_geodesic_core G hc x y x' 1 (SimpleGraph.dist_eq_one_iff_adj.mpr hxx')
          (by omega) (by omega) (by omega)
    exact (SimpleGraph.Adj.reachable (G := coreGraph G) ⟨hxx', hx, hx'c⟩).trans
      (ih x' y hx' hx'c hy)

/-- Theorem 2 (v): `R(G) - R(F) < 1` for the core `F`. -/
theorem core_RF (ilic : IlicStatement) [Nonempty V] (hc : G.Connected) (heq : randic G = rad G)
    (hcore : ∃ u, IsCore G u) (h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card)
    (hleafnbr : ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t) :
    randic G - randic (coreGraph G) < 1 := by
  obtain ⟨u0, hu0⟩ := hcore
  have hS : ∀ x y, (coreGraph G).Adj x y →
      x ∈ univ.filter (IsCore G) ∧ y ∈ univ.filter (IsCore G) := by
    intro x y h; simp [h.2.1, h.2.2]
  have hS' : ∀ x y, (coreGraph G).Adj x y → y ∈ univ.filter (IsCore G) := fun x y h => (hS x y h).2
  have hu0C : u0 ∈ univ.filter (IsCore G) := by simp [hu0]
  have : Nonempty {x // x ∈ univ.filter (IsCore G)} := ⟨⟨u0, hu0C⟩⟩
  have hFc : (subG (coreGraph G) (univ.filter (IsCore G))).Connected := by
    refine connected_subG hS' ⟨u0, hu0C⟩ (fun x hx y hy => core_reach G hc _ x y rfl ?_ ?_)
    · simpa using hx
    · simpa using hy
  have hdeg : ∀ a : {x // x ∈ univ.filter (IsCore G)},
      3 ≤ (subG (coreGraph G) (univ.filter (IsCore G))).degree a := by
    intro a
    have ha : IsCore G a.1 := (Finset.mem_filter.mp a.2).2
    rw [subG_degree hS', coreGraph_degree G a.1 ha]
    exact h3 a.1 ha
  have hIl := ilic _ (subG (coreGraph G) (univ.filter (IsCore G))) hFc
    (not_evenPath_of_degree _ ⟨u0, hu0C⟩ (hdeg _))
  have hne : randic (subG (coreGraph G) (univ.filter (IsCore G))) ≠
      rad (subG (coreGraph G) (univ.filter (IsCore G))) := by
    intro he
    have := main_delta_two (subG (coreGraph G) (univ.filter (IsCore G))) ilic hFc
      (fun v => by have := hdeg v; omega) he ⟨u0, hu0C⟩
    have := hdeg ⟨u0, hu0C⟩
    omega
  have hlt := lt_of_le_of_ne hIl (Ne.symm hne)
  rw [randic_subG hS] at hlt
  -- `rad G ≤ rad F + 1`
  obtain ⟨c, hcF⟩ := exists_ecc_eq_rad (subG (coreGraph G) (univ.filter (IsCore G)))
  have hcc : IsCore G c.1 := (Finset.mem_filter.mp c.2).2
  have hcore_d : ∀ y, IsCore G y → G.dist c.1 y ≤ ecc (subG (coreGraph G) (univ.filter (IsCore G))) c := by
    intro y hy
    have hyC : y ∈ univ.filter (IsCore G) := by simp [hy]
    have h1 := dist_le_ecc (subG (coreGraph G) (univ.filter (IsCore G))) c ⟨y, hyC⟩
    rw [dist_subG hS'] at h1
    have h2 := (core_reach G hc _ c.1 y rfl hcc hy).dist_anti (coreGraph_le G)
    exact le_trans h2 h1
  have hradG : rad G ≤ rad (subG (coreGraph G) (univ.filter (IsCore G))) + 1 := by
    refine le_trans (rad_le_ecc G c.1) (ecc_le G c.1 _ fun y => ?_)
    rw [← hcF]
    by_cases hy : IsCore G y
    · have := hcore_d y hy; omega
    · obtain ⟨t, hyt, htc⟩ := hleafnbr y hy
      have h1 := hcore_d t htc
      have h2 := hc.dist_triangle (u := c.1) (v := t) (w := y)
      have h3 : G.dist t y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hyt.symm
      omega
  have hradG' : (rad G : ℝ) ≤ rad (subG (coreGraph G) (univ.filter (IsCore G))) + 1 := by
    exact_mod_cast hradG
  linarith

end

end RR
