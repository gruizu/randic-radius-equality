import RandicRadius.Section7Graph
import RandicRadius.Packing

/-!
# Lemma 21 (packing), graph level

A maximal family `S` of core vertices, containing a vertex `x₀` of maximum degree, pairwise at
distance `≥ 3` and "3-connected" (linked by steps of length exactly 3), covers every core vertex
within distance 2. Counting the disjoint closed core neighbourhoods gives `N ≥ Δ + 4ℓ` and
`N ≥ Δ + 9ℓ - 10`, and the radius-halving lemma on the index graph gives
`rad G ≤ 3k + 3` with `2k ≤ ℓ + 1`, where `|S| = ℓ + 1`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An interior vertex of a geodesic has degree at least 2. -/
lemma interior_geodesic_core (hc : G.Connected) (a b z : V) (i : ℕ)
    (h1 : G.dist a z = i) (h2 : G.dist z b = G.dist a b - i) (hi0 : 0 < i)
    (hid : i < G.dist a b) : IsCore G z := by
  obtain ⟨y, hzy, hy⟩ := exists_adj_dist_pred G hc z a (i - 1)
    (by rw [SimpleGraph.dist_comm]; omega)
  obtain ⟨y', hzy', hy'⟩ := exists_adj_dist_pred G hc z b (G.dist a b - i - 1) (by omega)
  have hne : y ≠ y' := by
    intro e; subst e
    have t := hc.dist_triangle (u := a) (v := y) (w := b)
    have : G.dist a y = G.dist y a := SimpleGraph.dist_comm
    omega
  unfold IsCore
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({y, y'} : Finset V) ⊆ G.neighborFinset z := by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;> simpa
  calc 2 = ({y, y'} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Extension step: if some core vertex is at distance `≥ 3` from all of `S`, then some core
vertex is at distance `≥ 3` from all of `S` and at distance exactly 3 from a member of `S`. -/
lemma extend_step (hc : G.Connected) (S : Finset V) (hS : S.Nonempty) (z : V)
    (hz : IsCore G z) (hfar : ∀ s ∈ S, 3 ≤ G.dist s z) :
    ∃ z', IsCore G z' ∧ (∀ s ∈ S, 3 ≤ G.dist s z') ∧ ∃ s ∈ S, G.dist s z' = 3 := by
  obtain ⟨s0, hs0, hmin⟩ := S.exists_min_image (fun s => G.dist s z) hS
  have hm := hfar s0 hs0
  obtain ⟨z', hz1, hz2⟩ := exists_dist_split G hc 3 s0 z hm
  refine ⟨z', ?_, fun s hs => ?_, s0, hs0, hz1⟩
  · by_cases h3 : G.dist s0 z = 3
    · have : G.dist z' z = 0 := by omega
      have hreach : G.Reachable z' z := hc z' z
      rw [SimpleGraph.Reachable.dist_eq_zero_iff hreach] at this
      rw [this]; exact hz
    · exact interior_geodesic_core G hc s0 z z' 3 hz1 hz2 (by norm_num) (by omega)
  · have := hc.dist_triangle (u := s) (v := z') (w := z)
    have := hmin s hs
    omega

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One step of length exactly 3 inside `S`. -/
def Step3 (S : Finset V) (a b : V) : Prop := a ∈ S ∧ b ∈ S ∧ G.dist a b = 3

/-- Admissible packing families. -/
def Good (x0 : V) (S : Finset V) : Prop :=
  (∀ s ∈ S, IsCore G s) ∧ x0 ∈ S ∧ (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3 ≤ G.dist s t) ∧
    ∀ s ∈ S, Relation.ReflTransGen (Step3 G S) x0 s

lemma step3_mono {S T : Finset V} (h : S ⊆ T) {a b : V} (hab : Step3 G S a b) : Step3 G T a b :=
  ⟨h hab.1, h hab.2.1, hab.2.2⟩

lemma exists_cover (hc : G.Connected) (x0 : V) (hx0 : IsCore G x0) :
    ∃ S, Good G x0 S ∧ ∀ y, IsCore G y → ∃ s ∈ S, G.dist s y ≤ 2 := by
  classical
  set 𝓕 := (univ : Finset V).powerset.filter (Good G x0) with h𝓕
  have hne : 𝓕.Nonempty := by
    refine ⟨{x0}, ?_⟩
    simp only [h𝓕, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨by simpa using hx0, by simp, by simp, ?_⟩
    intro s hs; simp at hs; subst hs; exact Relation.ReflTransGen.refl
  obtain ⟨S, hS, hmax⟩ := 𝓕.exists_max_image Finset.card hne
  simp only [h𝓕, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
  refine ⟨S, hS, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hfar⟩ := hcon
  obtain ⟨hcore, hx0S, hpair, hconn⟩ := hS
  obtain ⟨z, hz, hzfar, s1, hs1, hs1z⟩ :=
    extend_step G hc S ⟨x0, hx0S⟩ y hy (fun s hs => by have := hfar s hs; omega)
  have hzS : z ∉ S := by
    intro hzS; have := hzfar z hzS; simp at this
  have hsub : S ⊆ insert z S := Finset.subset_insert _ _
  have hgood : Good G x0 (insert z S) := by
    refine ⟨?_, Finset.mem_insert_of_mem hx0S, ?_, ?_⟩
    · intro s hs; rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact hz
      · exact hcore s hs
    · intro s hs t ht hst
      rw [Finset.mem_insert] at hs ht
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · exact absurd rfl hst
      · rw [SimpleGraph.dist_comm]; exact hzfar t ht
      · exact hzfar s hs
      · exact hpair s hs t ht hst
    · intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.mono (fun a b h => step3_mono G hsub h) _ _ (hconn s1 hs1))
          ⟨hsub hs1, Finset.mem_insert_self _ _, hs1z⟩
      · exact Relation.ReflTransGen.mono (fun a b h => step3_mono G hsub h) _ _ (hconn t ht)
  have hmem : insert z S ∈ 𝓕 := by
    simp only [h𝓕, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact hgood
  have := hmax _ hmem
  rw [Finset.card_insert_of_notMem hzS] at this
  omega

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The index graph on a family: members joined when at distance exactly 3. -/
def idxGraph (S : Finset V) : SimpleGraph S where
  Adj a b := G.dist a.1 b.1 = 3
  symm := ⟨fun a b h => by simpa [SimpleGraph.dist_comm] using h⟩
  loopless := ⟨fun a h => by simp at h⟩

lemma dist_le_three_mul (hc : G.Connected) (S : Finset V) {a b : S} (p : (idxGraph G S).Walk a b) :
    G.dist a.1 b.1 ≤ 3 * p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rename_i x y z
    have h3 : G.dist x.1 y.1 = 3 := h
    have := hc.dist_triangle (u := x.1) (v := y.1) (w := z.1)
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma idxGraph_connected (x0 : V) (S : Finset V) (hS : Good G x0 S) :
    (idxGraph G S).Connected := by
  obtain ⟨-, hx0, -, hconn⟩ := hS
  have key : ∀ b, Relation.ReflTransGen (Step3 G S) x0 b → ∀ hb : b ∈ S,
      (idxGraph G S).Reachable ⟨x0, hx0⟩ ⟨b, hb⟩ := by
    intro b hrel
    induction hrel with
    | refl => intro _; rfl
    | tail _ hbc ih =>
      intro hc'
      exact (ih hbc.1).trans (SimpleGraph.Adj.reachable (G := idxGraph G S) hbc.2.2)
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  exact (key a.1 (hconn a.1 a.2) a.2).symm.trans (key b.1 (hconn b.1 b.2) b.2)

/-- Radius bound of Lemma 21: `rad G ≤ 3k + 3` with `2k ≤ |S|`. -/
lemma rad_le_of_cover [Nonempty V] (hc : G.Connected) (x0 : V) (S : Finset V) (hS : Good G x0 S)
    (hcov : ∀ y, IsCore G y → ∃ s ∈ S, G.dist s y ≤ 2)
    (hleafnbr : ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t) :
    ∃ k, 2 * k ≤ S.card ∧ rad G ≤ 3 * k + 3 := by
  have hx0 : x0 ∈ S := hS.2.1
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  have hK := idxGraph_connected G x0 S hS
  have h2 := two_mul_rad_le_card (idxGraph G S) hK
  rw [Fintype.card_coe] at h2
  refine ⟨rad (idxGraph G S), h2, ?_⟩
  obtain ⟨c0, hc0⟩ := exists_ecc_eq_rad (idxGraph G S)
  have hcs : ∀ s ∈ S, G.dist c0.1 s ≤ 3 * rad (idxGraph G S) := by
    intro s hs
    obtain ⟨p, hp⟩ := hK.exists_walk_length_eq_dist c0 ⟨s, hs⟩
    have h1 := dist_le_three_mul G hc S p
    have h2 : (idxGraph G S).dist c0 ⟨s, hs⟩ ≤ rad (idxGraph G S) := by
      rw [← hc0]; exact dist_le_ecc _ _ _
    simp only at h1
    omega
  refine le_trans (rad_le_ecc G c0.1) (ecc_le G c0.1 _ (fun y => ?_))
  by_cases hy : IsCore G y
  · obtain ⟨s, hs, hsy⟩ := hcov y hy
    have := hc.dist_triangle (u := c0.1) (v := s) (w := y)
    have := hcs s hs
    omega
  · obtain ⟨t, hyt, ht⟩ := hleafnbr y hy
    obtain ⟨s, hs, hst⟩ := hcov t ht
    have := hc.dist_triangle (u := c0.1) (v := s) (w := t)
    have := hc.dist_triangle (u := c0.1) (v := t) (w := y)
    have := hcs s hs
    have : G.dist t y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hyt.symm
    omega

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma card_ball_sum_le (x0 : V) (S : Finset V) (hS : Good G x0 S) :
    ∑ s ∈ S, ((coreNbr G s).card + 1) ≤ (univ.filter (IsCore G)).card := by
  obtain ⟨hcore, -, hpair, -⟩ := hS
  set B : V → Finset V := fun s => insert s (coreNbr G s) with hB
  have hnot : ∀ s, s ∉ coreNbr G s := by
    intro s h; unfold coreNbr at h; simp at h
  have hcardB : ∀ s ∈ S, (B s).card = (coreNbr G s).card + 1 := by
    intro s _; simp only [hB]; rw [Finset.card_insert_of_notMem (hnot s)]
  have hdist : ∀ s y, y ∈ B s → G.dist s y ≤ 1 := by
    intro s y hy
    simp only [hB, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · simp
    · unfold coreNbr at hy
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hy.1]
  have hdisj : (S : Set V).PairwiseDisjoint B := by
    intro s hs t ht hst
    rw [Function.onFun, Finset.disjoint_left]
    intro y hys hyt
    have h1 := hdist s y hys
    have h2 := hdist t y hyt
    have hr : G.Reachable s t := by
      by_contra hn
      have := hpair s hs t ht hst
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hn] at this; omega
    have hsy : G.Reachable s y := by
      by_contra hn
      have := hdist s y hys
      have h0 : G.dist s y = 0 := SimpleGraph.dist_eq_zero_of_not_reachable hn
      simp only [hB, Finset.mem_insert] at hys
      rcases hys with rfl | hys
      · exact hn (SimpleGraph.Reachable.refl _)
      · unfold coreNbr at hys
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hys
        exact hn hys.1.reachable
    have h4 := hpair s hs t ht hst
    have h3 : G.dist s t ≤ G.dist s y + G.dist y t := hsy.dist_triangle_left t
    have h5 : G.dist y t = G.dist t y := SimpleGraph.dist_comm
    omega
  have hsub : S.biUnion B ⊆ univ.filter (IsCore G) := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨s, hs, hy⟩ := hy
    simp only [hB, Finset.mem_insert] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | hy
    · exact hcore y hs
    · unfold coreNbr at hy; rw [Finset.mem_filter] at hy; exact hy.2
  rw [← Finset.sum_congr rfl hcardB, ← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

end


/-- Lemma 21 (packing), graph level. `x₀` is a core vertex of maximum degree `Δ = a_{x₀}`,
`N` the number of core vertices. Outputs `ℓ, k` with `N ≥ Δ + 4ℓ`, `N + 10 ≥ Δ + 9ℓ`,
`2k ≤ ℓ + 1` and `rad G ≤ 3k + 3`. -/
theorem packing [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (x0 : V) (hx0 : IsCore G x0)
    (h4 : ∀ u, IsCore G u → 4 ≤ G.degree u)
    (hleaf : ∀ u, IsCore G u → leafCnt G u ≤ 1)
    (h9 : ((univ.filter (IsCore G)).filter (fun u => G.degree u < 9)).card ≤ 2)
    (hleafnbr : ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t) :
    ∃ ℓ k : ℕ, G.degree x0 + 4 * ℓ ≤ (univ.filter (IsCore G)).card ∧
      G.degree x0 + 9 * ℓ ≤ (univ.filter (IsCore G)).card + 10 ∧
      2 * k ≤ ℓ + 1 ∧ rad G ≤ 3 * k + 3 := by
  obtain ⟨S, hS, hcov⟩ := exists_cover G hc x0 hx0
  obtain ⟨k, hk, hrad⟩ := rad_le_of_cover G hc x0 S hS hcov hleafnbr
  have hx0S : x0 ∈ S := hS.2.1
  have hcoreS := hS.1
  have hsum := card_ball_sum_le G x0 S hS
  set ℓ := (S.erase x0).card with hℓ
  have hcardS : S.card = ℓ + 1 := by rw [hℓ, Finset.card_erase_of_mem hx0S]; have := Finset.card_pos.mpr ⟨x0, hx0S⟩; omega
  refine ⟨ℓ, k, ?_, ?_, by omega, hrad⟩
  all_goals rw [← Finset.add_sum_erase S _ hx0S] at hsum
  · -- each ball has at least `a_s ≥ 4` elements
    have hb : ∀ s ∈ S, G.degree s ≤ (coreNbr G s).card + 1 := by
      intro s hs; have := card_coreNbr_add G s; have := hleaf s (hcoreS s hs); omega
    have hrest : 4 * ℓ ≤ ∑ s ∈ S.erase x0, ((coreNbr G s).card + 1) := by
      rw [hℓ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun s hs => le_trans (h4 s (hcoreS s (Finset.mem_of_mem_erase hs)))
        (hb s (Finset.mem_of_mem_erase hs)))
    have := hb x0 hx0S
    omega
  · have hb : ∀ s ∈ S, G.degree s ≤ (coreNbr G s).card + 1 := by
      intro s hs; have := card_coreNbr_add G s; have := hleaf s (hcoreS s hs); omega
    set E := (S.erase x0).filter (fun u => G.degree u < 9) with hE
    have hEsub : E ⊆ (univ.filter (IsCore G)).filter (fun u => G.degree u < 9) := by
      intro u hu
      simp only [hE, Finset.mem_filter, Finset.mem_erase] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcoreS u hu.1.2, hu.2⟩
    have hEcard : E.card ≤ 2 := le_trans (Finset.card_le_card hEsub) h9
    have hpt : ∀ s ∈ S.erase x0, 9 ≤ ((coreNbr G s).card + 1) + 5 * (if G.degree s < 9 then 1 else 0) := by
      intro s hs
      have hsS := Finset.mem_of_mem_erase hs
      have := h4 s (hcoreS s hsS); have := hb s hsS
      split_ifs <;> omega
    have hsum2 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, smul_eq_mul,
      mul_comm] at hsum2
    simp only [Nat.cast_id] at hsum2
    have := hb x0 hx0S
    rw [← hE] at hsum2
    omega

end RR
