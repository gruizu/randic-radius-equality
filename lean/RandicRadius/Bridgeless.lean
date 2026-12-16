import RandicRadius.Edge

open Finset

set_option linter.unusedSectionVars false

namespace RR

/-- The exceptional graphs of Ilić's theorem: paths with an even number `≥ 4` of vertices
(a connected acyclic graph of maximum degree `≤ 2` is a path). -/
def IsEvenPath {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  H.IsAcyclic ∧ (∀ w, H.degree w ≤ 2) ∧ Even (Fintype.card W) ∧ 4 ≤ Fintype.card W

/-- Statement of Ilić's theorem (arXiv:2612.21083): `R(G) ≥ rad(G)` for every connected
graph other than the even paths `P_{2s}`, `s ≥ 2`. Used as a hypothesis. -/
def IlicStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.Connected → ¬ IsEvenPath H → (rad H : ℝ) ≤ randic H

variable {V : Type} [Fintype V] [DecidableEq V]

lemma rad_mono [Nonempty V] (G H : SimpleGraph V) (hle : H ≤ G) (hH : H.Connected) :
    rad G ≤ rad H := by
  obtain ⟨x, hx⟩ := exists_ecc_eq_rad H
  rw [← hx]
  refine le_trans (rad_le_ecc G x) (ecc_le G x _ fun y => ?_)
  exact le_trans ((hH x y).dist_anti hle) (dist_le_ecc H x y)

/-- The bridgeless case: a connected graph of minimum degree `≥ 2` in which no edge is a bridge
and `R(G) = rad(G)` is 2-regular (hence an even cycle). -/
theorem bridgeless_two_regular (ilic : IlicStatement) [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hδ : ∀ v, 2 ≤ G.degree v)
    (hnb : ∀ u v, G.Adj u v → (del G u v).Connected) (heq : randic G = rad G) :
    ∀ v, G.degree v = 2 := by
  -- an edge minimising the degree sum
  obtain ⟨w⟩ := (inferInstance : Nonempty V)
  have hw : 0 < G.degree w := by have := hδ w; omega
  obtain ⟨w', hw'⟩ : ∃ w', G.Adj w w' := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_pos] at hw
    obtain ⟨w', h'⟩ := hw; exact ⟨w', by simpa using h'⟩
  let E := (univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  have hE : E.Nonempty := ⟨(w, w'), by simp [E, hw']⟩
  obtain ⟨⟨u, v⟩, hmem, hmin⟩ := exists_min_image E (fun p => G.degree p.1 + G.degree p.2) hE
  have h : G.Adj u v := by simpa [E] using hmem
  have hu : ∀ y, G.Adj u y → y ≠ v → G.degree v ≤ G.degree y := by
    intro y hy _
    have := hmin (u, y) (by simp [E, hy]); simp at this; omega
  have hv : ∀ y, G.Adj v y → y ≠ u → G.degree u ≤ G.degree y := by
    intro y hy _
    have := hmin (y, v) (by simp [E, hy.symm]); simp at this; omega
  have hlt := randic_del_lt G u v h (hδ u) (hδ v) hu hv
  have hconn := hnb u v h
  have hrad := rad_mono G (del G u v) (SimpleGraph.deleteEdges_le _) hconn
  by_cases hp : IsEvenPath (del G u v)
  · -- `G - uv` is a tree: count degrees
    have htree : (del G u v).IsTree := ⟨hconn, hp.1⟩
    have hcard := htree.card_edgeFinset
    have hedge : (del G u v).edgeFinset = G.edgeFinset \ {s(u, v)} := by
      ext e; simp [del, SimpleGraph.edgeSet_deleteEdges]
    have hmemE : s(u, v) ∈ G.edgeFinset := by simpa using h
    rw [hedge, card_sdiff_of_subset (by simpa using hmemE)] at hcard
    simp only [card_singleton] at hcard
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hpos : 1 ≤ #G.edgeFinset := card_pos.mpr ⟨_, hmemE⟩
    have h2 : ∑ x, G.degree x = ∑ _x : V, 2 := by
      rw [hsum, sum_const, card_univ, smul_eq_mul]; omega
    intro x
    exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => hδ i)).mp h2.symm x (mem_univ x)).symm
  · exfalso
    have := ilic V (del G u v) hconn hp
    have : (rad G : ℝ) ≤ rad (del G u v) := by exact_mod_cast hrad
    linarith

end RR
