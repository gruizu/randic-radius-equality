import RandicRadius.Basic

/-!
# Lemma 4 (arithmetic restriction): degrees are perfect squares

We use, as an explicit hypothesis, the following consequence of Besicovitch's theorem
(linear independence over `ℚ` of square roots of distinct squarefree integers):
a combination with positive rational coefficients of square roots of positive integers is
rational only if every integer involved is a perfect square.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RR

/-- Consequence of Besicovitch (1940), used as a hypothesis. -/
def BesicovitchStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ι → ℕ) (c : ι → ℚ), (∀ i, 0 < n i) → (∀ i, 0 < c i) →
    (∃ q : ℚ, ∑ i, (c i : ℝ) * Real.sqrt (n i) = q) → ∀ i, IsSquare (n i)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma one_le_degree_of_adj' {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, by simpa using h⟩

/-- If `R(G)` is rational, every product `d_u d_v` over an edge is a perfect square. -/
theorem edge_products_square (hB : BesicovitchStatement) (hq : ∃ q : ℚ, randic G = q) :
    ∀ u v, G.Adj u v → IsSquare (G.degree u * G.degree v) := by
  let ι := {p : V × V // G.Adj p.1 p.2}
  let n : ι → ℕ := fun p => G.degree p.1.1 * G.degree p.1.2
  let c : ι → ℚ := fun p => 1 / (2 * (n p : ℚ))
  have hn : ∀ i, 0 < n i := fun p =>
    Nat.mul_pos (one_le_degree_of_adj' G p.2) (one_le_degree_of_adj' G p.2.symm)
  have hc : ∀ i, 0 < c i := fun p => by
    have := hn p
    simp only [c]; positivity
  have hsum : ∑ i, (c i : ℝ) * Real.sqrt (n i) = randic G := by
    have e1 : ∀ i : ι, (c i : ℝ) * Real.sqrt (n i) =
        (1 / 2) * (1 / Real.sqrt ((G.degree i.1.1 : ℝ) * G.degree i.1.2)) := by
      intro i
      have hpos : (0 : ℝ) < n i := by exact_mod_cast hn i
      have hs : Real.sqrt (n i) ^ 2 = n i := Real.sq_sqrt hpos.le
      have hs0 : 0 < Real.sqrt (n i) := Real.sqrt_pos.mpr hpos
      have en : ((n i : ℕ) : ℝ) = (G.degree i.1.1 : ℝ) * G.degree i.1.2 := by
        simp only [n]; push_cast; ring
      rw [← en]
      simp only [c]
      push_cast
      field_simp
      rw [hs]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), ← Finset.mul_sum]
    unfold randic
    congr 1
    rw [← Finset.sum_product']
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_subtype_eq_sum_filter]
    · rw [Finset.univ_product_univ, Finset.subtype_univ]
  obtain ⟨q, hq⟩ := hq
  have := hB ι n c hn hc ⟨q, by rw [hsum, hq]⟩
  intro u v h
  exact this ⟨(u, v), h⟩

lemma isSquare_of_mul {a b : ℕ} (ha0 : 0 < a) (ha : IsSquare a) (hab : IsSquare (a * b)) :
    IsSquare b := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨t, ht⟩ := hab
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at ha0
    · exact h
  have hdvd : r ^ 2 ∣ t ^ 2 := ⟨b, by rw [sq, sq, ← ht]⟩
  obtain ⟨k, rfl⟩ := (Nat.pow_dvd_pow_iff (by norm_num)).mp hdvd
  refine ⟨k, ?_⟩
  have : r * r * b = r * r * (k * k) := by rw [ht]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr0 hr0) this

/-- Lemma 4: if `R(G)` is rational and `G` is connected with a leaf, all degrees are squares. -/
theorem degrees_square (hB : BesicovitchStatement) (hc : G.Connected)
    (hq : ∃ q : ℚ, randic G = q) (z : V) (hz : G.degree z = 1) :
    ∀ u, IsSquare (G.degree u) := by
  have he := edge_products_square G hB hq
  have key : ∀ {a b : V} (p : G.Walk a b), IsSquare (G.degree a) → IsSquare (G.degree b) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      exact ih (isSquare_of_mul (one_le_degree_of_adj' G h) ha (he _ _ h))
  intro u
  obtain ⟨p⟩ := hc z u
  exact key p ⟨1, by rw [hz]⟩

end RR
