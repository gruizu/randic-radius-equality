import RandicRadius.Bridge

/-!
# Bridges between vertices of degree at least 3 (graphs with leaves allowed)

Same argument as `RR.Bridge`, with the minimum-degree hypothesis replaced by
`d_u, d_v ≥ 3` at the ends of the bridge (then the graphs `A*`, `B*` are not paths).
-/

open Finset

set_option linter.unusedSectionVars false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bridge_core' (ilic : IlicStatement) [Nonempty V] (hc : G.Connected)
    (heq : randic G = rad G)
    (P : V → Prop) [DecidablePred P] (u v : V) (hu3 : 3 ≤ G.degree u) (hv3 : 3 ≤ G.degree v) (hPu : P u) (hPv : ¬ P v) (hadj : G.Adj u v)
    (hcut : ∀ x y, P x → ¬ P y → G.Adj x y → x = u ∧ y = v)
    (hrA : ∀ x, P x → Relation.ReflTransGen (fun a b => P a ∧ P b ∧ G.Adj a b) u x)
    (hrB : ∀ x, ¬ P x → Relation.ReflTransGen (fun a b => ¬ P a ∧ ¬ P b ∧ G.Adj a b) v x)
    (zA zB : V) (hzA : P zA) (hzB : ¬ P zB)
    (hA : ∀ y, P y → G.dist u y ≤ G.dist u zA) (hB : ∀ y, ¬ P y → G.dist v y ≤ G.dist v zB)
    (hle : G.dist u zA ≤ G.dist v zB) : False := by
  have hh : 1 ≤ G.dist u zA := by
    obtain ⟨y, hy, hyv⟩ : ∃ y, G.Adj u y ∧ y ≠ v := by
      have : 1 < #(G.neighborFinset u) := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
      by_cases hav : a = v
      · exact ⟨b, by simpa using hb, fun e => hab (hav.trans e.symm)⟩
      · exact ⟨a, by simpa using ha, hav⟩
    have hPy : P y := by
      by_contra hn; exact hyv (hcut u y hPu hn hy).2
    have := hA y hPy
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hy] at this; exact this
  set h := G.dist u zA with hhdef
  set j := G.dist v zB with hjdef
  have hm : 2 ≤ h + 1 := by omega
  let rA : {x // P x} := ⟨u, hPu⟩
  let rB : {x // ¬ P x} := ⟨v, hPv⟩
  have cutA : Cut G P rA v := ⟨hPv, hadj, hcut⟩
  have cutB : Cut G (fun x => ¬ P x) rB u := ⟨not_not.mpr hPu, hadj.symm, fun x y hx hy hxy => by
      have := hcut y x (not_not.mp hy) hx hxy.symm; exact ⟨this.2, this.1⟩⟩
  have connA := attach_connected G P rA (h + 1) (by omega) hrA
  have connB := attach_connected G (fun x => ¬ P x) rB (h + 1) (by omega) hrB
  have notpA : ¬ IsEvenPath (attach G P rA (h + 1)) := by
    rintro ⟨-, hd2, -⟩
    have := hd2 (.inl rA)
    rw [degree_attach_inl G P rA (h + 1) v cutA (by omega)] at this
    change G.degree u ≤ 2 at this
    omega
  have notpB : ¬ IsEvenPath (attach G (fun x => ¬ P x) rB (h + 1)) := by
    rintro ⟨-, hd2, -⟩
    have := hd2 (.inl rB)
    rw [degree_attach_inl G _ rB (h + 1) u cutB (by omega)] at this
    change G.degree v ≤ 2 at this
    omega
  have iA := ilic _ (attach G P rA (h + 1)) connA notpA
  have iB := ilic _ (attach G (fun x => ¬ P x) rB (h + 1)) connB notpB
  -- radius of A* is at least h + 1
  have radA : h + 1 ≤ rad (attach G P rA (h + 1)) := by
    apply le_rad; intro w
    have hd : G.dist zA u + h + 1 ≤
        (attach G P rA (h + 1)).dist (.inl ⟨zA, hzA⟩) (.inr ⟨h, by omega⟩) :=
      dist_attach_lr G P rA (h + 1) hc connA ⟨zA, hzA⟩ ⟨h, by omega⟩
    have hzu : G.dist zA u = h := SimpleGraph.dist_comm
    have tri := connA.dist_triangle (u := .inl ⟨zA, hzA⟩) (v := w) (w := .inr ⟨h, by omega⟩)
    have c1 : (attach G P rA (h + 1)).dist (.inl ⟨zA, hzA⟩) w
        = (attach G P rA (h + 1)).dist w (.inl ⟨zA, hzA⟩) := SimpleGraph.dist_comm
    have e1 := dist_le_ecc (attach G P rA (h + 1)) w (.inl ⟨zA, hzA⟩)
    have e2 := dist_le_ecc (attach G P rA (h + 1)) w (.inr ⟨h, by omega⟩)
    omega
  -- radius of G is at most the radius of G'
  have radB : rad G ≤ rad (attach G (fun x => ¬ P x) rB (h + 1)) := by
    apply le_rad; rintro (x | i)
    · refine le_trans (rad_le_ecc G x) (ecc_le G x _ fun y => ?_)
      by_cases hy : P y
      · have t1 := hc.dist_triangle (u := (x : V)) (v := v) (w := y)
        have t2 := hc.dist_triangle (u := v) (v := u) (w := y)
        have dvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        have hy' := hA y hy
        have hd : G.dist x v + h + 1 ≤ (attach G (fun x => ¬ P x) rB (h + 1)).dist
            (.inl x) (.inr ⟨h, by omega⟩) :=
          dist_attach_lr G _ rB (h + 1) hc connB x ⟨h, by omega⟩
        have e := dist_le_ecc (attach G (fun x => ¬ P x) rB (h + 1)) (.inl x) (.inr ⟨h, by omega⟩)
        omega
      · have hd := dist_attach_ll G _ rB (h + 1) hc connB x ⟨y, hy⟩
        have e := dist_le_ecc (attach G (fun x => ¬ P x) rB (h + 1)) (.inl x) (.inl ⟨y, hy⟩)
        exact le_trans hd e
    · have hv : ecc G v ≤ j + 1 := by
        apply ecc_le; intro y
        by_cases hy : P y
        · have t2 := hc.dist_triangle (u := v) (v := u) (w := y)
          have dvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
          have := hA y hy; omega
        · have := hB y hy; omega
      have hd : G.dist zB v + i.val + 1 ≤ (attach G (fun x => ¬ P x) rB (h + 1)).dist
          (.inl ⟨zB, hzB⟩) (.inr i) := dist_attach_lr G _ rB (h + 1) hc connB ⟨zB, hzB⟩ i
      have hzv : G.dist zB v = j := SimpleGraph.dist_comm
      have c1 : (attach G (fun x => ¬ P x) rB (h + 1)).dist (.inl ⟨zB, hzB⟩) (.inr i)
          = (attach G (fun x => ¬ P x) rB (h + 1)).dist (.inr i) (.inl ⟨zB, hzB⟩) :=
        SimpleGraph.dist_comm
      have e := dist_le_ecc (attach G (fun x => ¬ P x) rB (h + 1)) (.inr i) (.inl ⟨zB, hzB⟩)
      have := rad_le_ecc G v
      omega
  -- the Randić values
  have RA : randic (attach G P rA (h + 1)) = X G P + 1 / Real.sqrt (2 * G.degree u)
      + ((((h + 1 : ℕ) : ℝ) - 2) / 2 + 1 / Real.sqrt 2) := randic_attach G P rA (h + 1) v cutA hm
  have RB : randic (attach G (fun x => ¬ P x) rB (h + 1)) = X G (fun x => ¬ P x)
      + 1 / Real.sqrt (2 * G.degree v) + ((((h + 1 : ℕ) : ℝ) - 2) / 2 + 1 / Real.sqrt 2) :=
    randic_attach G _ rB (h + 1) u cutB hm
  have RG := randic_split G P u v hPu hPv hadj hcut
  have sc := bridge_scalar (G.degree u) (G.degree v) (by exact_mod_cast (show 2 ≤ G.degree u by omega))
    (by exact_mod_cast (show 2 ≤ G.degree v by omega))
  have pos := (bridge_decrease (1 / Real.sqrt 2) (1 / Real.sqrt 2) le_rfl le_rfl).2
  have radA' : ((h : ℝ) + 1) ≤ rad (attach G P rA (h + 1)) := by exact_mod_cast radA
  have radB' : (rad G : ℝ) ≤ rad (attach G (fun x => ¬ P x) rB (h + 1)) := by exact_mod_cast radB
  have h2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  push_cast at RA RB
  linarith


theorem no_bridge' (ilic : IlicStatement) [Nonempty V] (hc : G.Connected)
    (heq : randic G = rad G) (u v : V) (hu3 : 3 ≤ G.degree u) (hv3 : 3 ≤ G.degree v)
    (hadj : G.Adj u v) :
    (del G u v).Connected := by
  classical
  by_contra hnc
  have F1 : ∀ x, (del G u v).Reachable u x ∨ (del G u v).Reachable v x := by
    intro x
    have hx := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc u x)
    induction hx with
    | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @tail b c _ hbc ih =>
      by_cases e : s(b, c) = s(u, v)
      · rcases Sym2.eq_iff.mp e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (SimpleGraph.Reachable.refl _)
        · exact Or.inl (SimpleGraph.Reachable.refl _)
      · have dadj : (del G u v).Adj b c := (del_adj G u v b c).mpr ⟨hbc, e⟩
        exact ih.elim (fun h => Or.inl (h.trans dadj.reachable))
          (fun h => Or.inr (h.trans dadj.reachable))
  have F2 : ¬ (del G u v).Reachable u v := by
    intro huv; apply hnc
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨u, fun x => (F1 x).elim id (fun h => huv.trans h)⟩
  let P : V → Prop := fun x => (del G u v).Reachable u x
  have F4 : ∀ x, ¬ P x → (del G u v).Reachable v x := fun x hx => (F1 x).resolve_left hx
  have F5 : ∀ x, (del G u v).Reachable v x → ¬ P x := fun x hv hu => F2 (hu.trans hv.symm)
  have hPu : P u := SimpleGraph.Reachable.refl _
  have hPv : ¬ P v := F2
  have hcut : ∀ x y, P x → ¬ P y → G.Adj x y → x = u ∧ y = v := by
    intro x y hx hy hxy
    by_cases e : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp e with h | ⟨rfl, rfl⟩
      · exact h
      · exact absurd hx hPv
    · exact absurd (hx.trans ((del_adj G u v x y).mpr ⟨hxy, e⟩).reachable) hy
  have hrA : ∀ x, P x → Relation.ReflTransGen (fun a b => P a ∧ P b ∧ G.Adj a b) u x := by
    intro x hx
    exact rtg_side G (del G u v) (SimpleGraph.deleteEdges_le _) u x
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hx)
  have hrB : ∀ x, ¬ P x →
      Relation.ReflTransGen (fun a b => ¬ P a ∧ ¬ P b ∧ G.Adj a b) v x := by
    intro x hx
    have := rtg_side G (del G u v) (SimpleGraph.deleteEdges_le _) v x
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (F4 x hx))
    exact (Relation.ReflTransGen.mono (p := fun a b => ¬ P a ∧ ¬ P b ∧ G.Adj a b)
      (fun a b h => ⟨F5 a h.1, F5 b h.2.1, h.2.2⟩)) _ _ this
  obtain ⟨zA, hzAm, hzA⟩ := exists_max_image (univ.filter P) (fun y => G.dist u y)
    ⟨u, by simp [hPu]⟩
  obtain ⟨zB, hzBm, hzB⟩ := exists_max_image (univ.filter (fun x => ¬ P x)) (fun y => G.dist v y)
    ⟨v, by simp [hPv]⟩
  simp only [mem_filter, mem_univ, true_and] at hzAm hzBm hzA hzB
  by_cases hle : G.dist u zA ≤ G.dist v zB
  · exact bridge_core' G ilic hc heq P u v hu3 hv3 hPu hPv hadj hcut hrA hrB zA zB hzAm hzBm
      hzA hzB hle
  · refine bridge_core' G ilic hc heq (fun x => ¬ P x) v u hv3 hu3 hPv (not_not.mpr hPu) hadj.symm
      (fun x y hx hy hxy => ?_) hrB (fun x hx => ?_) zB zA hzBm (not_not.mpr hzAm) hzB
      (fun y hy => hzA y (not_not.mp hy)) (by omega)
    · have := hcut y x (not_not.mp hy) hx hxy.symm; exact ⟨this.2, this.1⟩
    · exact (Relation.ReflTransGen.mono (p := fun a b => ¬ ¬ P a ∧ ¬ ¬ P b ∧ G.Adj a b)
        (fun a b h => ⟨not_not.mpr h.1, not_not.mpr h.2.1, h.2.2⟩)) _ _ (hrA x (not_not.mp hx))

end RR
