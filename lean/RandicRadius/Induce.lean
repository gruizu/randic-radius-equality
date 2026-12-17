import RandicRadius.Basic
import RandicRadius.Edge

/-!
# Graphs on a vertex subset

`subG H S` is `H` seen as a graph on the subtype `S`. When every edge of `H` lies inside `S`
(the other vertices are isolated), it has the same Randić index, the same degrees and the same
distances. This is how deleting vertices (leaves, a vertex of degree 4) is expressed so that
Ilić's theorem, stated for connected graphs, can be applied.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

section
variable (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)

def subG : SimpleGraph {x // x ∈ S} where
  Adj a b := H.Adj a.1 b.1
  symm := ⟨fun a b h => h.symm⟩
  loopless := ⟨fun a h => H.loopless.irrefl a.1 h⟩

instance : DecidableRel (subG H S).Adj := fun a b => inferInstanceAs (Decidable (H.Adj a.1 b.1))

lemma subG_adj (a b : {x // x ∈ S}) : (subG H S).Adj a b ↔ H.Adj a.1 b.1 := Iff.rfl

variable {H S}

lemma subG_degree (hS : ∀ x y, H.Adj x y → y ∈ S) (a : {x // x ∈ S}) :
    (subG H S).degree a = H.degree a.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    subG_adj]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb
  · intro h; exact ⟨⟨y, hS _ _ h⟩, h, rfl⟩

lemma randic_subG (hS : ∀ x y, H.Adj x y → x ∈ S ∧ y ∈ S) :
    randic (subG H S) = randic H := by
  have hS' : ∀ x y, H.Adj x y → y ∈ S := fun x y h => (hS x y h).2
  rw [randic_eq, randic_eq]
  congr 1
  have hpt : ∀ a b : {x // x ∈ S}, T (subG H S) a b = T H a.1 b.1 := by
    intro a b; unfold T; rw [subG_degree hS', subG_degree hS']; rfl
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpt a b))]
  rw [Finset.sum_coe_sort S (fun x => ∑ b : {x // x ∈ S}, T H x b.1)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_coe_sort S (fun y => T H x y))]
  have hz : ∀ x y, (x ∉ S ∨ y ∉ S) → T H x y = 0 := by
    intro x y h; unfold T
    rw [if_neg]; intro hxy; have := hS x y hxy; tauto
  rw [Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ?_)]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => hz x y (Or.inr hy))
  · exact Finset.sum_eq_zero (fun y _ => hz x y (Or.inl hx))

lemma walk_lift (hS : ∀ x y, H.Adj x y → y ∈ S) :
    ∀ {x y : V} (p : H.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
      ∃ q : (subG H S).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = p.length := by
  intro x y p
  induction p with
  | nil => intro hx hy; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons h p ih =>
    rename_i a b c
    intro ha hc
    obtain ⟨q, hq⟩ := ih (hS a b h) hc
    refine ⟨SimpleGraph.Walk.cons (show (subG H S).Adj ⟨a, ha⟩ ⟨b, hS a b h⟩ from h) q, ?_⟩
    simp [hq]

/-- The inclusion `subG H S → H` as a graph homomorphism. -/
def subG_hom : subG H S →g H where
  toFun := Subtype.val
  map_rel' h := h

lemma dist_subG (hS : ∀ x y, H.Adj x y → y ∈ S) (a b : {x // x ∈ S}) :
    (subG H S).dist a b = H.dist a.1 b.1 := by
  by_cases hr : H.Reachable a.1 b.1
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := walk_lift hS p a.2 b.2
    have hq' : (subG H S).dist a b ≤ H.dist a.1 b.1 := by
      rw [← hp, ← hq]; exact SimpleGraph.dist_le q
    have hsr : (subG H S).Reachable a b := ⟨q⟩
    obtain ⟨q2, hq2⟩ := hsr.exists_walk_length_eq_dist
    have : H.dist a.1 b.1 ≤ (subG H S).dist a b := by
      rw [← hq2, ← SimpleGraph.Walk.length_map subG_hom q2]
      exact SimpleGraph.dist_le _
    omega
  · have hsr : ¬ (subG H S).Reachable a b := fun ⟨q⟩ => hr ⟨q.map subG_hom⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr, SimpleGraph.dist_eq_zero_of_not_reachable hsr]

lemma connected_subG (hS : ∀ x y, H.Adj x y → y ∈ S) (hne : S.Nonempty)
    (hr : ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y) : (subG H S).Connected := by
  have : Nonempty {x // x ∈ S} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  obtain ⟨p⟩ := hr a.1 a.2 b.1 b.2
  obtain ⟨q, -⟩ := walk_lift hS p a.2 b.2
  exact ⟨q⟩

end

end RR
