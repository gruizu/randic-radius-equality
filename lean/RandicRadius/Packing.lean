import RandicRadius.Basic

/-!
# Radius of a connected graph is at most half its order

Used for the radius bound in the packing lemma (Lemma 21): the auxiliary graph on the packing
family is connected, so it has a vertex within `⌊k/2⌋` steps of all `k` family members.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

lemma exists_adj_dist_pred (G : SimpleGraph V) (hc : G.Connected) (a b : V) (d : ℕ)
    (h : G.dist a b = d + 1) : ∃ a', G.Adj a a' ∧ G.dist a' b = d := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  cases p with
  | nil => simp at h
  | cons hadj q =>
    rename_i a'
    refine ⟨a', hadj, le_antisymm ?_ ?_⟩
    · have := SimpleGraph.dist_le q
      simp at hp; omega
    · have h1 := hc.dist_triangle (u := a) (v := a') (w := b)
      have h2 : G.dist a a' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega

lemma exists_dist_split (G : SimpleGraph V) (hc : G.Connected) :
    ∀ (i : ℕ) (a b : V), i ≤ G.dist a b →
      ∃ z, G.dist a z = i ∧ G.dist z b = G.dist a b - i := by
  intro i
  induction i with
  | zero => intro a b _; exact ⟨a, by simp, by simp⟩
  | succ i ih =>
    intro a b hi
    obtain ⟨a', hadj, ha'⟩ := exists_adj_dist_pred G hc a b (G.dist a b - 1) (by omega)
    obtain ⟨z, hz1, hz2⟩ := ih a' b (by omega)
    refine ⟨z, le_antisymm ?_ ?_, by omega⟩
    · have := hc.dist_triangle (u := a) (v := a') (w := z)
      have h2 : G.dist a a' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    · have := hc.dist_triangle (u := a) (v := z) (w := b)
      omega

/-- A connected graph on `n` vertices has radius at most `n / 2`. -/
theorem two_mul_rad_le_card [Nonempty V] (G : SimpleGraph V) (hc : G.Connected) :
    2 * rad G ≤ Fintype.card V := by
  obtain ⟨c, hc_ecc⟩ := exists_ecc_eq_rad G
  set e := rad G with he
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · rw [he0]; omega
  obtain ⟨u, hu⟩ := exists_dist_eq_ecc G c
  rw [hc_ecc] at hu
  obtain ⟨c', hcc', hc'u⟩ := exists_adj_dist_pred G hc c u (e - 1) (by omega)
  obtain ⟨w, hw⟩ := exists_dist_eq_ecc G c'
  have hc'w : e ≤ G.dist c' w := by rw [hw]; exact rad_le_ecc G c'
  have hd1 : G.dist c c' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcc'
  have hd1' : G.dist c' c = 1 := by rw [SimpleGraph.dist_comm]; exact hd1
  have hcw_le : G.dist c w ≤ e := by rw [← hc_ecc]; exact dist_le_ecc G c w
  have hcw_ge : e - 1 ≤ G.dist c w := by
    have := hc.dist_triangle (u := c') (v := c) (w := w); omega
  -- vertices on a geodesic from `c'` to `u`
  have hP : ∀ j : ℕ, ∃ p, 1 ≤ j → j ≤ e → G.dist c' p = j - 1 ∧ G.dist c p = j := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ e
    · obtain ⟨p, hp1, hp2⟩ := exists_dist_split G hc (j - 1) c' u (by omega)
      refine ⟨p, fun _ _ => ⟨hp1, le_antisymm ?_ ?_⟩⟩
      · have := hc.dist_triangle (u := c) (v := c') (w := p); omega
      · have := hc.dist_triangle (u := c) (v := p) (w := u); omega
    · exact ⟨c, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  have hQ : ∀ j : ℕ, ∃ q, 1 ≤ j → j ≤ e - 1 → G.dist c q = j ∧ G.dist q w = G.dist c w - j := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ e - 1
    · obtain ⟨q, hq1, hq2⟩ := exists_dist_split G hc j c w (by omega)
      exact ⟨q, fun _ _ => ⟨hq1, hq2⟩⟩
    · exact ⟨c, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose P hP using hP
  choose Q hQ using hQ
  set IP := Finset.Icc 1 e
  set IQ := Finset.Icc 1 (e - 1)
  have hPinj : Set.InjOn P IP := by
    intro j hj k hk hjk
    simp only [IP, Finset.coe_Icc, Set.mem_Icc] at hj hk
    have a := (hP j hj.1 hj.2).2; have b := (hP k hk.1 hk.2).2
    rw [hjk] at a; omega
  have hQinj : Set.InjOn Q IQ := by
    intro j hj k hk hjk
    simp only [IQ, Finset.coe_Icc, Set.mem_Icc] at hj hk
    have a := (hQ j hj.1 hj.2).1; have b := (hQ k hk.1 hk.2).1
    rw [hjk] at a; omega
  have hdisj : Disjoint (IP.image P) (IQ.image Q) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [IP, IQ, Finset.mem_image, Finset.mem_Icc] at hx hx'
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨k, hk, hkq⟩ := hx'
    have p1 := hP j hj.1 hj.2
    have q1 := hQ k hk.1 hk.2
    rw [hkq] at q1
    have hjk : j = k := by omega
    have := hc.dist_triangle (u := c') (v := P j) (w := w)
    omega
  have hcnot : c ∉ IP.image P ∪ IQ.image Q := by
    simp only [IP, IQ, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists,
      not_and]
    refine ⟨fun j hj hpc => ?_, fun j hj hqc => ?_⟩
    · have := (hP j hj.1 hj.2).2; rw [hpc] at this; simp at this; omega
    · have := (hQ j hj.1 hj.2).1; rw [hqc] at this; simp at this; omega
  have hcard : (insert c (IP.image P ∪ IQ.image Q)).card = 2 * e := by
    rw [Finset.card_insert_of_notMem hcnot, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hPinj, Finset.card_image_of_injOn hQinj]
    simp only [IP, IQ, Nat.card_Icc]
    omega
  rw [← hcard]
  exact Finset.card_le_univ _

end RR
