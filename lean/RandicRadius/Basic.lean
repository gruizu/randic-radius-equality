import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Randić index, as half the sum over ordered adjacent pairs. -/
noncomputable def randic (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (1 / 2) * ∑ x, ∑ y, if G.Adj x y then 1 / Real.sqrt ((G.degree x : ℝ) * G.degree y) else 0

/-- Eccentricity (meaningful for connected graphs). -/
noncomputable def ecc (G : SimpleGraph V) (x : V) : ℕ := univ.sup (fun y => G.dist x y)

/-- Radius. -/
noncomputable def rad [Nonempty V] (G : SimpleGraph V) : ℕ := univ.inf' univ_nonempty (ecc G)

lemma dist_le_ecc (G : SimpleGraph V) (x y : V) : G.dist x y ≤ ecc G x :=
  le_sup (f := fun y => G.dist x y) (mem_univ y)

lemma rad_le_ecc [Nonempty V] (G : SimpleGraph V) (x : V) : rad G ≤ ecc G x :=
  inf'_le _ (mem_univ x)

lemma exists_ecc_eq_rad [Nonempty V] (G : SimpleGraph V) : ∃ x, ecc G x = rad G := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_inf' (s := (univ : Finset V)) univ_nonempty (ecc G)
  exact ⟨x, hx.symm⟩

lemma le_rad [Nonempty V] (G : SimpleGraph V) (k : ℕ) (h : ∀ x, k ≤ ecc G x) : k ≤ rad G := by
  obtain ⟨x, hx⟩ := exists_ecc_eq_rad G
  rw [← hx]; exact h x

lemma ecc_le (G : SimpleGraph V) (x : V) (k : ℕ) (h : ∀ y, G.dist x y ≤ k) : ecc G x ≤ k :=
  Finset.sup_le (fun y _ => h y)

lemma exists_dist_eq_ecc [Nonempty V] (G : SimpleGraph V) (x : V) : ∃ y, G.dist x y = ecc G x := by
  obtain ⟨y, -, hy⟩ := exists_mem_eq_sup (s := (univ : Finset V)) univ_nonempty (fun y => G.dist x y)
  exact ⟨y, hy.symm⟩

/-- A 1-Lipschitz integer potential bounds distances from below. -/
lemma walk_length_ge (G : SimpleGraph V) (f : V → ℤ)
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∀ {a b : V} (p : G.Walk a b), |f a - f b| ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    have := walk_length_ge G f hf p
    have h1 := hf _ _ h
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc _ ≤ |f _ - f _| + |f _ - f _| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

lemma dist_ge_of_lipschitz (G : SimpleGraph V) (hc : G.Connected) (f : V → ℤ)
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) (a b : V) : |f a - f b| ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := (hc a b).exists_walk_length_eq_dist
  rw [← hp]; exact walk_length_ge G f hf p

/-- Distance to a fixed vertex is 1-Lipschitz. -/
lemma dist_lipschitz (G : SimpleGraph V) (hc : G.Connected) (z : V) :
    ∀ x y, G.Adj x y → |((G.dist x z : ℕ) : ℤ) - G.dist y z| ≤ 1 := by
  intro x y h
  have h1 : G.dist x z ≤ G.dist y z + 1 := by
    have := hc.dist_triangle (u := x) (v := y) (w := z)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this; omega
  have h2 : G.dist y z ≤ G.dist x z + 1 := by
    have := hc.dist_triangle (u := y) (v := x) (w := z)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.symm] at this; omega
  rw [abs_le]; constructor <;> push_cast <;> omega

end RR
