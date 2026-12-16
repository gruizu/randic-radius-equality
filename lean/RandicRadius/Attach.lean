import RandicRadius.Bridgeless

open Finset

set_option linter.unusedSectionVars false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : V → Prop) [DecidablePred S] (r : {x // S x}) (m : ℕ)

/-- The side `S` of `G` (induced) with a pendant path `p_0, …, p_{m-1}` attached at `r`
(`r` is adjacent to `p_0`). -/
def attach : SimpleGraph ({x // S x} ⊕ Fin m) where
  Adj a b := match a, b with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => x = r ∧ i.val = 0
    | .inr i, .inl y => y = r ∧ i.val = 0
    | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by
    intro a b h
    rcases a with x | i <;> rcases b with y | j
    · exact h.symm
    · exact h
    · exact h
    · exact Or.symm h⟩
  loopless := ⟨by
    intro a h
    rcases a with x | i
    · exact G.loopless.irrefl _ h
    · simp at h⟩

instance : DecidableRel (attach G S r m).Adj := fun a b =>
  match a, b with
  | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
  | .inl x, .inr i => inferInstanceAs (Decidable (x = r ∧ i.val = 0))
  | .inr i, .inl y => inferInstanceAs (Decidable (y = r ∧ i.val = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

@[simp] lemma attach_ll (x y : {x // S x}) : (attach G S r m).Adj (.inl x) (.inl y) ↔ G.Adj x y :=
  Iff.rfl
@[simp] lemma attach_lr (x : {x // S x}) (i : Fin m) :
    (attach G S r m).Adj (.inl x) (.inr i) ↔ x = r ∧ i.val = 0 := Iff.rfl
@[simp] lemma attach_rl (i : Fin m) (y : {x // S x}) :
    (attach G S r m).Adj (.inr i) (.inl y) ↔ y = r ∧ i.val = 0 := Iff.rfl
@[simp] lemma attach_rr (i j : Fin m) :
    (attach G S r m).Adj (.inr i) (.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

lemma degree_eq_sum {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) :
    H.degree a = ∑ b, if H.Adj a b then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

/-- Cut hypothesis: the only edge of `G` leaving `S` is `r r'`. -/
structure Cut (r' : V) : Prop where
  out : ¬ S r'
  adj : G.Adj r r'
  only : ∀ x y, S x → ¬ S y → G.Adj x y → x = r.1 ∧ y = r'

lemma sum_out_side (r' : V) (hc : Cut G S r r') (x : {x // S x}) :
    (∑ y : {y // ¬ S y}, if G.Adj x y then 1 else 0) = if x = r then 1 else 0 := by
  by_cases hx : x = r
  · subst hx
    rw [if_pos rfl, Finset.sum_eq_single ⟨r', hc.out⟩]
    · simp [hc.adj]
    · intro b _ hb
      rw [if_neg]; intro hadj
      exact hb (Subtype.ext (hc.only _ _ x.2 b.2 hadj).2)
    · simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg]; intro hadj
    exact hx (Subtype.ext (hc.only _ _ x.2 b.2 hadj).1)

lemma degree_attach_inl (r' : V) (hc : Cut G S r r') (hm : 1 ≤ m) (x : {x // S x}) :
    (attach G S r m).degree (.inl x) = G.degree x := by
  rw [degree_eq_sum, degree_eq_sum, Fintype.sum_sum_type,
    ← Fintype.sum_subtype_add_sum_subtype S (fun y => if G.Adj x y then 1 else 0)]
  congr 1
  simp only [attach_lr]
  rw [sum_out_side G S r r' hc x]
  by_cases hx : x = r
  · subst hx
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; rw [if_neg]; rintro ⟨-, h0⟩; exact hb (Fin.ext h0)
    · simp
  · simp [hx]

lemma sum_fin_succ_eq (i m : ℕ) :
    (∑ j : Fin m, if i + 1 = j.val then 1 else 0) = if i + 1 < m then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i + 1 = j then 1 else 0) m, Finset.sum_ite_eq]
  simp

lemma sum_fin_pred_eq (i m : ℕ) (hi : i < m) :
    (∑ j : Fin m, if j.val + 1 = i then 1 else 0) = if 1 ≤ i then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 = i then 1 else 0) m]
  by_cases h : 1 ≤ i
  · rw [if_pos h, Finset.sum_eq_single (i - 1)]
    · simp; omega
    · intro b _ hb; rw [if_neg]; omega
    · intro hn; simp at hn; omega
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega

lemma degree_attach_inr (hm : 2 ≤ m) (i : Fin m) :
    (attach G S r m).degree (.inr i) = if i.val + 1 < m then 2 else 1 := by
  rw [degree_eq_sum, Fintype.sum_sum_type]
  simp only [attach_rl, attach_rr]
  have h1 : (∑ y : {x // S x}, if y = r ∧ i.val = 0 then 1 else 0) = if i.val = 0 then 1 else 0 := by
    by_cases h0 : i.val = 0
    · rw [if_pos h0, Finset.sum_eq_single r] <;> simp_all
    · simp [h0]
  have h2 : ∀ j : Fin m, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0)
      = (if i.val + 1 = j.val then 1 else 0) + (if j.val + 1 = i.val then 1 else 0) := by
    intro j; by_cases a : i.val + 1 = j.val
    · have : ¬ j.val + 1 = i.val := by omega
      simp [a, this]
    · simp [a]
  rw [h1, Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, sum_fin_succ_eq,
    sum_fin_pred_eq _ _ i.2]
  have := i.2
  split_ifs <;> omega


/-- Half the sum of the pair contributions inside the side `S`, with `G`-degrees. -/
noncomputable def X : ℝ := (1 / 2) * ∑ x : {x // S x}, ∑ y : {x // S x}, T G x y

lemma T_symm (x y : V) : T G x y = T G y x := by
  unfold T
  by_cases h : G.Adj x y
  · simp [h, h.symm, mul_comm]
  · rw [if_neg h, if_neg (fun e : G.Adj y x => h e.symm)]

/-- Value of the path part of `R`. -/
lemma path_sum (m : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ range m, (if i + 1 < m then
        (1 / Real.sqrt (((if i + 1 < m then 2 else 1 : ℕ) : ℝ) * ((if i + 2 < m then 2 else 1 : ℕ) : ℝ)))
        else 0)) = ((m : ℝ) - 2) / 2 + 1 / Real.sqrt 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk : ∀ i ∈ range k, (if i + 1 < k + 2 then
        (1 / Real.sqrt (((if i + 1 < k + 2 then 2 else 1 : ℕ) : ℝ)
          * ((if i + 2 < k + 2 then 2 else 1 : ℕ) : ℝ))) else 0) = (1 / 2 : ℝ) := by
    intro i hi; simp at hi
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    norm_num [h4]
  rw [Finset.sum_congr rfl hk]
  simp
  push_cast; ring

lemma inner_succ (m i : ℕ) (F : ℕ → ℝ) :
    (∑ j : Fin m, if i + 1 = j.val then F j.val else 0) = if i + 1 < m then F (i + 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i + 1 = j then F j else 0) m, Finset.sum_ite_eq]
  simp

lemma randic_attach (r' : V) (hc : Cut G S r r') (hm : 2 ≤ m) :
    randic (attach G S r m)
      = X G S + 1 / Real.sqrt (2 * G.degree r) + (((m : ℝ) - 2) / 2 + 1 / Real.sqrt 2) := by
  have dl := degree_attach_inl G S r m r' hc (by omega)
  have dr := degree_attach_inr G S r m hm
  rw [randic_eq, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type]
  -- block inl-inl
  have b1 : ∀ x y : {x // S x}, T (attach G S r m) (.inl x) (.inl y) = T G x y := by
    intro x y; unfold T; rw [dl, dl]; rfl
  -- block inl-inr
  have b2 : (∑ x : {x // S x}, ∑ i : Fin m, T (attach G S r m) (.inl x) (.inr i))
      = 1 / Real.sqrt (2 * G.degree r) := by
    rw [Finset.sum_eq_single r, Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · unfold T; rw [if_pos ⟨rfl, rfl⟩, dl, dr]; simp; rw [if_pos (by omega), mul_comm]; norm_num
    · intro b _ hb; unfold T; rw [if_neg]; rintro ⟨-, h0⟩; exact hb (Fin.ext h0)
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro i _; unfold T; rw [if_neg]; rintro ⟨h, -⟩
      exact hb h
    · simp
  have b3 : (∑ i : Fin m, ∑ x : {x // S x}, T (attach G S r m) (.inr i) (.inl x))
      = 1 / Real.sqrt (2 * G.degree r) := by
    rw [← b2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro i _
    unfold T; simp only [attach_rl, attach_lr]; rw [mul_comm]
  have b4 : (∑ i : Fin m, ∑ j : Fin m, T (attach G S r m) (.inr i) (.inr j))
      = 2 * (((m : ℝ) - 2) / 2 + 1 / Real.sqrt 2) := by
    let w : ℕ → ℕ := fun i => if i + 1 < m then 2 else 1
    have hT : ∀ i j : Fin m, T (attach G S r m) (.inr i) (.inr j)
        = (if i.val + 1 = j.val then 1 / Real.sqrt ((w i : ℝ) * w j) else 0)
          + (if j.val + 1 = i.val then 1 / Real.sqrt ((w j : ℝ) * w i) else 0) := by
      intro i j; unfold T; simp only [attach_rr]; rw [dr, dr]
      by_cases a : i.val + 1 = j.val
      · have : ¬ j.val + 1 = i.val := by omega
        simp [a, this, w]
      · by_cases b : j.val + 1 = i.val
        · simp [a, b, w, mul_comm]
        · simp [a, b]
    simp only [hT, Finset.sum_add_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hin : ∀ i : Fin m, (∑ j : Fin m, if i.val + 1 = j.val then
        1 / Real.sqrt ((w i : ℝ) * w j) else 0)
        = if i.val + 1 < m then 1 / Real.sqrt ((w i.val : ℝ) * w (i.val + 1)) else 0 := by
      intro i; exact inner_succ m i.val (fun j => 1 / Real.sqrt ((w i : ℝ) * w j))
    simp only [hin]
    have key : (∑ i : Fin m, if i.val + 1 < m then
        1 / Real.sqrt ((w i.val : ℝ) * w (i.val + 1)) else 0) = ((m : ℝ) - 2) / 2 + 1 / Real.sqrt 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < m then
        1 / Real.sqrt ((w i : ℝ) * w (i + 1)) else 0) m]
      exact path_sum m hm
    rw [key]; ring
  simp only [Finset.sum_add_distrib, b1, b2, b3, b4]
  unfold X; ring


lemma attach_connected (hm : 1 ≤ m)
    (hrch : ∀ x, S x → Relation.ReflTransGen (fun a b => S a ∧ S b ∧ G.Adj a b) r.1 x) :
    (attach G S r m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl r, ?_⟩
  have hl : ∀ c, Relation.ReflTransGen (fun a b => S a ∧ S b ∧ G.Adj a b) r.1 c →
      ∀ hc : S c, (attach G S r m).Reachable (.inl r) (.inl ⟨c, hc⟩) := by
    intro c h
    induction h with
    | refl => intro hc; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hc
      exact (ih hbc.1).trans (SimpleGraph.Adj.reachable (by simpa using hbc.2.2))
  have hr : ∀ k (hk : k < m), (attach G S r m).Reachable (.inl r) (.inr ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact SimpleGraph.Adj.reachable (by simp)
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (by simp))
  rintro (x | i)
  · exact hl x.1 (hrch x.1 x.2) x.2
  · exact hr i.1 i.2

lemma sum_path_degrees (hm : 1 ≤ m) :
    (∑ i : Fin m, (if i.val + 1 < m then 2 else 1 : ℕ)) = 2 * m - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < m then 2 else 1) m]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (by simp at hi; omega))]
  simp; omega

/-- The attached graph is never a tree when all side degrees are `≥ 2`. -/
lemma attach_not_acyclic (r' : V) (hc : Cut G S r r') (hm : 2 ≤ m)
    (hδ : ∀ x : {x // S x}, 2 ≤ G.degree x) (hconn : (attach G S r m).Connected) :
    ¬ (attach G S r m).IsAcyclic := by
  intro hac
  have htree : (attach G S r m).IsTree := ⟨hconn, hac⟩
  have hcard := htree.card_edgeFinset
  have hsum := (attach G S r m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_attach_inl G S r m r' hc (by omega), degree_attach_inr G S r m hm] at hsum
  rw [sum_path_degrees m (by omega)] at hsum
  have h1 : 2 * Fintype.card {x // S x} ≤ ∑ x : {x // S x}, G.degree x := by
    calc 2 * Fintype.card {x // S x} = ∑ _x : {x // S x}, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hδ x)
  rw [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

lemma dist_attach_ll (hG : G.Connected) (hA : (attach G S r m).Connected) (x y : {x // S x}) :
    G.dist x y ≤ (attach G S r m).dist (.inl x) (.inl y) := by
  let f : {x // S x} ⊕ Fin m → ℤ := fun a => match a with
    | .inl z => G.dist z y
    | .inr i => G.dist r y + i.val + 1
  have hf : ∀ a b, (attach G S r m).Adj a b → |f a - f b| ≤ 1 := by
    rintro (z | i) (z' | j) h
    · exact dist_lipschitz G hG y z z' h
    · obtain ⟨rfl, h0⟩ := h; simp [f, h0]
    · obtain ⟨rfl, h0⟩ := h; simp [f, h0]
    · simp only [attach_rr] at h; simp only [f]; rw [abs_le]; constructor <;> omega
  have := dist_ge_of_lipschitz _ hA f hf (.inl x) (.inl y)
  simp [f] at this
  exact_mod_cast this

lemma dist_attach_lr (hG : G.Connected) (hA : (attach G S r m).Connected) (x : {x // S x})
    (i : Fin m) : G.dist x r + i.val + 1 ≤ (attach G S r m).dist (.inl x) (.inr i) := by
  let f : {x // S x} ⊕ Fin m → ℤ := fun a => match a with
    | .inl z => -(G.dist z r : ℤ)
    | .inr i => i.val + 1
  have hf : ∀ a b, (attach G S r m).Adj a b → |f a - f b| ≤ 1 := by
    rintro (z | i) (z' | j) h
    · have := dist_lipschitz G hG r z z' h
      simp only [f]; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
    · obtain ⟨rfl, h0⟩ := h; simp [f, h0]
    · obtain ⟨rfl, h0⟩ := h; simp [f, h0]
    · simp only [attach_rr] at h; simp only [f]; rw [abs_le]; constructor <;> omega
  have := dist_ge_of_lipschitz _ hA f hf (.inl x) (.inr i)
  simp only [f] at this
  rw [abs_le] at this
  have := this.1
  omega

end RR
