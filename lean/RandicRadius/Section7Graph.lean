import RandicRadius.Bridgeless
import RandicRadius.Section7

/-!
# Section 7, graph level

Lemma 15 of the note: in an equality graph, deleting an edge whose removal keeps the graph
connected and does not produce an even path cannot decrease the Randić index.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Lemma 15 (`A_e ≥ 0`): if `R(G) = rad(G)`, `G - uv` is connected and is not an even path,
then `R(G) ≤ R(G - uv)`. Uses Ilić's theorem as a hypothesis. -/
theorem lemma15 (ilic : IlicStatement) [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (heq : randic G = rad G) (hc : (del G u v).Connected)
    (hne : ¬ IsEvenPath (del G u v)) : randic G ≤ randic (del G u v) := by
  have h1 : rad G ≤ rad (del G u v) := rad_mono G (del G u v) (SimpleGraph.deleteEdges_le _) hc
  have h2 := ilic V (del G u v) hc hne
  rw [heq]
  exact le_trans (by exact_mod_cast h1) h2

/-- A graph with a vertex of degree `≥ 3` is not an even path. -/
lemma not_evenPath_of_degree {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (w : W) (hw : 3 ≤ H.degree w) : ¬ IsEvenPath H := by
  rintro ⟨-, h, -⟩
  have := h w
  omega


/-! ## Exact edge-deletion formula -/

lemma step_eq (a d : ℝ) (ha : 1 ≤ a) :
    1 / Real.sqrt ((a - 1) * d) - 1 / Real.sqrt (a * d) = ca a / Real.sqrt d := by
  rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  unfold ca; simp only [one_div, mul_inv]; ring

lemma step_eq' (a d : ℝ) (ha : 1 ≤ a) :
    1 / Real.sqrt (d * (a - 1)) - 1 / Real.sqrt (d * a) = ca a / Real.sqrt d := by
  rw [mul_comm d, mul_comm d]; exact step_eq a d ha

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)

lemma one_le_degree_of_adj (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, by simpa using h⟩

/-- Pointwise exact change of the summand `T` when the edge `uv` is deleted. -/
lemma T_exact (h : G.Adj u v) (x y : V) :
    T (del G u v) x y - T G x y =
      (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then
          -(1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)) else 0)
      + (if x = u ∧ y ≠ v ∧ G.Adj u y then ca (G.degree u) / Real.sqrt (G.degree y) else 0)
      + (if y = u ∧ x ≠ v ∧ G.Adj x u then ca (G.degree u) / Real.sqrt (G.degree x) else 0)
      + (if x = v ∧ y ≠ u ∧ G.Adj v y then ca (G.degree v) / Real.sqrt (G.degree y) else 0)
      + (if y = v ∧ x ≠ u ∧ G.Adj x v then ca (G.degree v) / Real.sqrt (G.degree x) else 0) := by
  have huv : u ≠ v := h.ne
  have du := del_degree_u G u v h
  have dv := del_degree_v G u v h
  have cu : ((del G u v).degree u : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [← du]; push_cast; ring
  have cv : ((del G u v).degree v : ℝ) = (G.degree v : ℝ) - 1 := by
    rw [← dv]; push_cast; ring
  have a1 : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj G u v h
  have b1 : (1 : ℝ) ≤ G.degree v := by exact_mod_cast one_le_degree_of_adj G v u h.symm
  unfold T
  by_cases hxu : x = u
  · subst hxu
    by_cases hyv : y = v
    · subst hyv
      simp [del_adj, h, huv, huv.symm]
    · by_cases hadj : G.Adj x y
      · have hyx : y ≠ x := hadj.ne.symm
        have dy := del_degree_other G x v y hyx hyv
        have hd' : (del G x v).Adj x y := by
          rw [del_adj]; exact ⟨hadj, fun e => hyv (Sym2.congr_right.mp e)⟩
        simp only [hd', hadj, ite_true, hyv, huv, hyx, false_and, and_false, or_false,
          false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
        rw [dy, cu]
        exact step_eq _ _ a1
      · have hd' : ¬ (del G x v).Adj x y := fun e => hadj ((del_adj G x v x y).mp e).1
        simp [hd', hadj, hyv, huv]
  · by_cases hxv : x = v
    · subst hxv
      by_cases hyu : y = u
      · subst hyu
        simp [del_adj, h.symm, huv, huv.symm, hxu]
        rw [mul_comm]
      · by_cases hadj : G.Adj x y
        · have hyx : y ≠ x := hadj.ne.symm
          have dy := del_degree_other G u x y hyu hyx
          have hd' : (del G u x).Adj x y := by
            rw [del_adj]; refine ⟨hadj, fun e => hyu ?_⟩
            rw [Sym2.eq_swap (a := u)] at e; exact Sym2.congr_right.mp e
          simp only [hd', hadj, ite_true, hyu, hxu, hyx, false_and, and_false, or_false,
            false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
          rw [dy, cv]
          exact step_eq _ _ b1
        · have hd' : ¬ (del G u x).Adj x y := fun e => hadj ((del_adj G u x x y).mp e).1
          simp [hd', hadj, hyu, hxu]
    · have dx := del_degree_other G u v x hxu hxv
      by_cases hyu : y = u
      · subst hyu
        by_cases hadj : G.Adj x y
        · have hd' : (del G y v).Adj x y := by
            rw [del_adj]; refine ⟨hadj, fun e => ?_⟩
            rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxu h1
            · exact hxv h1
          simp only [hd', hadj, ite_true, hxu, hxv, huv, false_and, and_false, or_false,
            false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
          rw [dx, cu]
          exact step_eq' _ _ a1
        · have hd' : ¬ (del G y v).Adj x y := fun e => hadj ((del_adj G y v x y).mp e).1
          simp [hd', hadj, hxu, hxv, huv, huv.symm]
      · by_cases hyv : y = v
        · subst hyv
          by_cases hadj : G.Adj x y
          · have hd' : (del G u y).Adj x y := by
              rw [del_adj]; refine ⟨hadj, fun e => ?_⟩
              rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxu h1
              · exact hxv h1
            simp only [hd', hadj, ite_true, hxu, hxv, hyu, false_and, and_false, or_false,
              false_or, ite_false, not_false_eq_true, and_self, add_zero, zero_add, ne_eq, true_and]
            rw [dx, cv]
            exact step_eq' _ _ b1
          · have hd' : ¬ (del G u y).Adj x y := fun e => hadj ((del_adj G u y x y).mp e).1
            simp [hd', hadj, hxu, hxv, huv, huv.symm]
        · have dy := del_degree_other G u v y hyu hyv
          have hiff : (del G u v).Adj x y ↔ G.Adj x y := by
            rw [del_adj]; constructor
            · exact fun e => e.1
            · intro e; refine ⟨e, fun e2 => ?_⟩
              rcases Sym2.eq_iff.mp e2 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxu h1
              · exact hxv h1
          simp only [hiff, dx, dy, hxu, hxv, hyu, hyv, false_and, and_false, or_false,
            false_or, ite_false, sub_self, add_zero]

end

lemma sum_indf_x (u : V) (P : V → Prop) [DecidablePred P] (f : V → ℝ) :
    ∑ x, ∑ y, (if x = u ∧ P y then f y else 0) = ∑ y ∈ univ.filter P, f y := by
  simp only [ite_and]
  rw [Finset.sum_eq_single u]
  · simp [Finset.sum_filter]
  · intro b _ hb; simp [hb]
  · simp

lemma sum_indf_y (u : V) (P : V → Prop) [DecidablePred P] (f : V → ℝ) :
    ∑ x, ∑ y, (if y = u ∧ P x then f x else 0) = ∑ y ∈ univ.filter P, f y := by
  rw [Finset.sum_comm]; exact sum_indf_x u P f

/-- Sum of `1/√deg` over the neighbours of `u` other than `v`. -/
noncomputable def nbrSum (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  ∑ y ∈ univ.filter (fun y => y ≠ v ∧ G.Adj u y), 1 / Real.sqrt (G.degree y)

/-- Exact edge-deletion formula:
`R(G - uv) = R(G) - 1/√(a_u a_v) + c(a_u) Σ_{y ∈ N(u)∖v} 1/√d_y + c(a_v) Σ_{y ∈ N(v)∖u} 1/√d_y`,
with `c(a) = 1/√(a-1) - 1/√a`. -/
theorem randic_del_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (h : G.Adj u v) :
    randic (del G u v) = randic G - 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)
      + ca (G.degree u) * nbrSum G u v + ca (G.degree v) * nbrSum G v u := by
  have huv : u ≠ v := h.ne
  have hd : ∑ x, ∑ y, T (del G u v) x y - ∑ x, ∑ y, T G x y =
      2 * -(1 / Real.sqrt ((G.degree u : ℝ) * G.degree v))
      + 2 * (ca (G.degree u) * nbrSum G u v) + 2 * (ca (G.degree v) * nbrSum G v u) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, T_exact G u v h, Finset.sum_add_distrib]
    rw [sum_ind_pair u v huv,
      sum_indf_x u (fun y => y ≠ v ∧ G.Adj u y) (fun y => ca (G.degree u) / Real.sqrt (G.degree y)),
      sum_indf_y u (fun x => x ≠ v ∧ G.Adj x u) (fun x => ca (G.degree u) / Real.sqrt (G.degree x)),
      sum_indf_x v (fun y => y ≠ u ∧ G.Adj v y) (fun y => ca (G.degree v) / Real.sqrt (G.degree y)),
      sum_indf_y v (fun x => x ≠ u ∧ G.Adj x v) (fun x => ca (G.degree v) / Real.sqrt (G.degree x))]
    have e1 : univ.filter (fun x => x ≠ v ∧ G.Adj x u) = univ.filter (fun y => y ≠ v ∧ G.Adj u y) := by
      ext; simp [G.adj_comm]
    have e2 : univ.filter (fun x => x ≠ u ∧ G.Adj x v) = univ.filter (fun y => y ≠ u ∧ G.Adj v y) := by
      ext; simp [G.adj_comm]
    rw [e1, e2]
    have s1 : ∑ y ∈ univ.filter (fun y => y ≠ v ∧ G.Adj u y),
        ca (G.degree u) / Real.sqrt (G.degree y) = ca (G.degree u) * nbrSum G u v := by
      unfold nbrSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have s2 : ∑ y ∈ univ.filter (fun y => y ≠ u ∧ G.Adj v y),
        ca (G.degree v) / Real.sqrt (G.degree y) = ca (G.degree v) * nbrSum G v u := by
      unfold nbrSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [s1, s2]
    ring
  rw [randic_eq, randic_eq]
  linarith


/-! ## Summing the deletion formula over the core edges -/

/-- Sum of `1/√deg` over all neighbours of `u`. -/
noncomputable def nbrTot (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ :=
  ∑ y ∈ G.neighborFinset u, 1 / Real.sqrt (G.degree y)

lemma nbrSum_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (h : G.Adj u v) :
    nbrSum G u v = nbrTot G u - 1 / Real.sqrt (G.degree v) := by
  unfold nbrSum nbrTot
  have e : univ.filter (fun y => y ≠ v ∧ G.Adj u y) = (G.neighborFinset u).erase v := by
    ext y; simp
  rw [e, Finset.sum_erase_eq_sub (by simpa using h)]

/-- Core vertices: the non-leaves. -/
def IsCore (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop := 2 ≤ G.degree x

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsCore G) :=
  fun x => inferInstanceAs (Decidable (2 ≤ G.degree x))

/-- Core neighbours of `u`. -/
def coreNbr (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (G.neighborFinset u).filter (IsCore G)

/-- `A_{uv} = R(G - uv) - R(G)`. -/
noncomputable def Aedge (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  randic (del G u v) - randic G

/-- Vertex form of identity (eq:sum): summing `A_{uv}` over the oriented core edges `(u,v)`.
Each core edge is counted twice, so the left side is `2 Σ_{e ∈ E(F)} A_e`. -/
theorem sum_Aedge (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u, Aedge G u v =
      - ∑ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u,
          1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)
      + 2 * ∑ u ∈ univ.filter (IsCore G), ca (G.degree u) *
          ((coreNbr G u).card * nbrTot G u - ∑ v ∈ coreNbr G u, 1 / Real.sqrt (G.degree v)) := by
  -- pointwise formula
  have hpt : ∀ u ∈ univ.filter (IsCore G), ∀ v ∈ coreNbr G u, Aedge G u v =
      - 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)
      + ca (G.degree u) * (nbrTot G u - 1 / Real.sqrt (G.degree v))
      + ca (G.degree v) * (nbrTot G v - 1 / Real.sqrt (G.degree u)) := by
    intro u _ v hv
    have h : G.Adj u v := by
      unfold coreNbr at hv; simp at hv; exact hv.1
    unfold Aedge
    rw [randic_del_eq G u v h, nbrSum_eq G u v h, nbrSum_eq G v u h.symm]
    ring
  rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (hpt u hu))]
  simp only [Finset.sum_add_distrib]
  -- the third sum equals the second one after swapping the orientation
  have hswap : ∑ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u,
        ca (G.degree v) * (nbrTot G v - 1 / Real.sqrt (G.degree u)) =
      ∑ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u,
        ca (G.degree u) * (nbrTot G u - 1 / Real.sqrt (G.degree v)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, coreNbr,
        SimpleGraph.mem_neighborFinset] at hp ⊢
      exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, coreNbr,
        SimpleGraph.mem_neighborFinset] at hp ⊢
      exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  rw [hswap]
  have hinner : ∀ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u,
        ca (G.degree u) * (nbrTot G u - 1 / Real.sqrt (G.degree v)) =
      ca (G.degree u) * ((coreNbr G u).card * nbrTot G u
        - ∑ v ∈ coreNbr G u, 1 / Real.sqrt (G.degree v)) := by
    intro u _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  have hneg : ∀ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u,
      -1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) =
      - ∑ v ∈ coreNbr G u, 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) := by
    intro u _; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  ring


/-! ## Lemma 19: `T < 6` -/

lemma ca_mul_pred (a : ℝ) (ha : 1 ≤ a) :
    ca a * (a - 1) = (Real.sqrt (a * (a - 1)) - (a - 1)) * (1 / Real.sqrt a) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have hq2 : Real.sqrt (a - 1) ^ 2 = a - 1 := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_mul (by linarith)]
  unfold ca
  set q := Real.sqrt (a - 1) with hqdef
  set s := Real.sqrt a with hsdef
  rw [← hq2]
  by_cases hq : q = 0
  · rw [hq]; simp
  · field_simp

lemma vertex_bound (a σ ε : ℝ) (ha : 2 ≤ a) (hσ : 0 ≤ σ) (hε : ε = 0 ∨ ε = 1) :
    -(σ * (1 / Real.sqrt a)) + 2 * (ca a * ((a - ε) * (σ + ε) - σ))
      ≤ -(σ * (1 / Real.sqrt a)) / (4 * a) + ε * (1 / Real.sqrt a) := by
  set i := 1 / Real.sqrt a with hi
  have hi0 : 0 < i := by rw [hi]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  set f := Real.sqrt (a * (a - 1)) - (a - 1) with hf
  have hfb : f < 1 / 2 - 1 / (8 * a) := f_lt_half_sub a (by linarith)
  have hF : ca a * (a - 1) = f * i := ca_mul_pred a (by linarith)
  have hc : 0 ≤ ca a := ca_nonneg a ha
  have ha0 : 0 < a := by linarith
  set k := 1 / (8 * a) with hk
  have hk0 : 0 < k := by rw [hk]; positivity
  have h4 : 1 / (4 * a) = 2 * k := by rw [hk]; field_simp; ring
  have e4 : -(σ * i) / (4 * a) = -(σ * i) * (1 / (4 * a)) := by ring
  rw [e4, h4]
  rcases hε with rfl | rfl
  · have : ca a * ((a - 0) * (σ + 0) - σ) = f * i * σ := by rw [← hF]; ring
    rw [this]
    nlinarith [mul_pos hi0 hk0, mul_nonneg hσ hi0.le, mul_nonneg (mul_nonneg hσ hi0.le) hk0.le,
      mul_le_mul_of_nonneg_left hfb.le (mul_nonneg hσ hi0.le)]
  · have : ca a * ((a - 1) * (σ + 1) - σ) = f * i * (σ + 1) - ca a * σ := by rw [← hF]; ring
    rw [this]
    have hcs : 0 ≤ ca a * σ := mul_nonneg hc hσ
    nlinarith [mul_pos hi0 hk0, mul_nonneg hσ hi0.le, mul_nonneg (mul_nonneg hσ hi0.le) hk0.le,
      mul_le_mul_of_nonneg_left hfb.le (mul_nonneg hσ hi0.le),
      mul_le_mul_of_nonneg_left hfb.le hi0.le]

/-- Number of leaf (non-core) neighbours of `u`. -/
def leafCnt (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ((G.neighborFinset u).filter (fun y => ¬ IsCore G y)).card

lemma card_coreNbr_add (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (coreNbr G u).card + leafCnt G u = G.degree u := by
  unfold coreNbr leafCnt
  rw [Finset.card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree]

lemma nbrTot_split (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    nbrTot G u = ∑ v ∈ coreNbr G u, 1 / Real.sqrt (G.degree v) + leafCnt G u := by
  unfold nbrTot coreNbr leafCnt
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset u) (IsCore G)]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
  have h2 : ¬ 2 ≤ G.degree y := hy.2
  have h1 : 1 ≤ G.degree y := one_le_degree_of_adj G y u hy.1.symm
  have : G.degree y = 1 := by omega
  simp [this]

/-- Lemma 19 (graph level): if every core-edge deletion has `A_e ≥ 0` (Lemma 15), every core
vertex has at most one leaf neighbour, and the leaf budget `Σ_S a_s^{-1/2} < 3/2` holds
(Lemma 16), then `T = Σ_{uv ∈ E(F)} (a_u a_v)^{-1/2} (a_u^{-1} + a_v^{-1}) < 6`
(written as a sum over oriented core edges). -/
theorem T_lt_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (hA : ∀ u ∈ univ.filter (IsCore G), ∀ v ∈ coreNbr G u, 0 ≤ Aedge G u v)
    (hleaf : ∀ u, IsCore G u → leafCnt G u ≤ 1)
    (hbud : ∑ u ∈ univ.filter (IsCore G), (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) < 3 / 2) :
    ∑ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u,
      1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) / G.degree u < 6 := by
  have h0 : 0 ≤ ∑ u ∈ univ.filter (IsCore G), ∑ v ∈ coreNbr G u, Aedge G u v :=
    Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv => hA u hu v hv))
  rw [sum_Aedge] at h0
  set σ : V → ℝ := fun u => ∑ v ∈ coreNbr G u, 1 / Real.sqrt (G.degree v) with hσdef
  have hw : ∀ u v : V, 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)
      = 1 / Real.sqrt (G.degree u) * (1 / Real.sqrt (G.degree v)) := by
    intro u v; rw [Real.sqrt_mul (by positivity)]; simp only [one_div, mul_inv]
  have hrow : ∀ u, ∑ v ∈ coreNbr G u, 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)
      = σ u * (1 / Real.sqrt (G.degree u)) := by
    intro u; simp only [hw, hσdef, ← Finset.mul_sum]; ring
  have hrowT : ∀ u, ∑ v ∈ coreNbr G u, 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) / G.degree u
      = σ u * (1 / Real.sqrt (G.degree u)) / G.degree u := by
    intro u; rw [← hrow, Finset.sum_div]
  have hcard : ∀ u, ((coreNbr G u).card : ℝ) = G.degree u - leafCnt G u := by
    intro u; have := card_coreNbr_add G u
    have : ((coreNbr G u).card : ℝ) + leafCnt G u = G.degree u := by exact_mod_cast this
    linarith
  -- per-vertex bound
  have hv : ∀ u ∈ univ.filter (IsCore G),
      -(σ u * (1 / Real.sqrt (G.degree u))) + 2 * (ca (G.degree u) *
        ((coreNbr G u).card * nbrTot G u - σ u))
      ≤ -(σ u * (1 / Real.sqrt (G.degree u))) / (4 * G.degree u)
        + (leafCnt G u : ℝ) * (1 / Real.sqrt (G.degree u)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCore] at hu
    have hε : (leafCnt G u : ℝ) = 0 ∨ (leafCnt G u : ℝ) = 1 := by
      have := hleaf u hu
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]
    rw [hcard u, nbrTot_split G u]
    exact vertex_bound (G.degree u) (σ u) (leafCnt G u) (by exact_mod_cast hu)
      (Finset.sum_nonneg (fun _ _ => by positivity)) hε
  have hsum := Finset.sum_le_sum hv
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  simp only [hrow] at h0
  rw [Finset.sum_congr rfl (fun u _ => hrowT u)]
  have hT : ∑ u ∈ univ.filter (IsCore G), -(σ u * (1 / Real.sqrt (G.degree u))) / (4 * G.degree u)
      = -(1 / 4) * ∑ u ∈ univ.filter (IsCore G), σ u * (1 / Real.sqrt (G.degree u)) / G.degree u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => ?_)
    field_simp
  rw [hT] at hsum
  linarith

end RR
