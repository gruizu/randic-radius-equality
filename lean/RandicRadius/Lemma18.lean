import RandicRadius.Lemma17
import RandicRadius.Induce
import RandicRadius.Packing

/-!
# Lemma 18 (a core vertex of degree 4 is a support vertex), graph level
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace RR

variable {V : Type} [Fintype V] [DecidableEq V]

lemma leaf_unique_nbr (H : SimpleGraph V) [DecidableRel H.Adj] {z s t : V} (hz : H.degree z = 1)
    (hzs : H.Adj z s) (hzt : H.Adj z t) : t = s := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hz
  obtain ⟨a, ha⟩ := hz
  have h1 : s ∈ H.neighborFinset z := by simpa using hzs
  have h2 : t ∈ H.neighborFinset z := by simpa using hzt
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

/-- Distances from a leaf go through its neighbour. -/
lemma leaf_dist (H : SimpleGraph V) [DecidableRel H.Adj] (hc : H.Connected) {z s : V}
    (hz : H.degree z = 1) (hzs : H.Adj z s) (y : V) (hy : y ≠ z) :
    H.dist z y = H.dist s y + 1 := by
  have h1 : H.dist z s = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hzs
  have hup := hc.dist_triangle (u := z) (v := s) (w := y)
  have hpos : H.dist z y ≠ 0 := by
    rw [Ne, SimpleGraph.Reachable.dist_eq_zero_iff (hc z y)]; exact fun h => hy h.symm
  obtain ⟨z', hzz', hd⟩ := exists_adj_dist_pred H hc z y (H.dist z y - 1) (by omega)
  have := leaf_unique_nbr H hz hzs hzz'
  subst this
  omega


lemma vdel_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : vdel G v ≤ G :=
  fun _ _ h => h.1

/-- Lemma 18 (ii): if `a_v = 4`, `v` has a support neighbour `s` with leaf `z`, and `G - v` is
connected, then `R(G) = rad(G)` is impossible. -/
theorem lemma18_conn (ilic : IlicStatement) [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (heq : randic G = rad G) (v s z : V) (hv4 : G.degree v = 4)
    (hvs : G.Adj v s) (hsz : G.Adj s z) (hz1 : G.degree z = 1) (hs4 : 4 ≤ G.degree s)
    (hconn : ∀ x y, x ≠ v → y ≠ v → (vdel G v).Reachable x y) : False := by
  have hsv : s ≠ v := fun h => G.loopless.irrefl v (h ▸ hvs)
  have hzs : z ≠ s := fun h => G.loopless.irrefl s (h ▸ hsz)
  have hzv : z ≠ v := by
    intro h; rw [h] at hz1; rw [hz1] at hv4; norm_num at hv4
  have hzadjv : ¬ G.Adj z v := by
    intro h; exact hsv (leaf_unique_nbr G hz1 hsz.symm h).symm
  have hS : ∀ x y, (vdel G v).Adj x y → x ∈ (univ.erase v) ∧ y ∈ (univ.erase v) := by
    intro x y h
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨h.2.1, h.2.2⟩
  have hS' : ∀ x y, (vdel G v).Adj x y → y ∈ (univ.erase v) := fun x y h => (hS x y h).2
  have hsS : s ∈ (univ.erase v) := by simp [hsv]
  have hzS : z ∈ (univ.erase v) := by simp [hzv]
  have hne : (univ.erase v).Nonempty := ⟨s, hsS⟩
  have : Nonempty {x // x ∈ (univ.erase v)} := ⟨⟨s, hsS⟩⟩
  have hH'c : (subG (vdel G v) (univ.erase v)).Connected := by
    refine connected_subG hS' hne (fun x hx y hy => hconn x y ?_ ?_)
    · simpa using hx
    · simpa using hy
  -- Ilić on `G - v`
  have hdeg_s : 3 ≤ (subG (vdel G v) (univ.erase v)).degree ⟨s, hsS⟩ := by
    rw [subG_degree hS']
    change 3 ≤ (vdel G v).degree s
    have := vdel_degree G v s hsv
    rw [if_pos hvs.symm] at this
    omega
  have hIl := ilic {x // x ∈ (univ.erase v)} (subG (vdel G v) (univ.erase v)) hH'c (not_evenPath_of_degree _ _ hdeg_s)
  rw [randic_subG hS] at hIl
  have h17 := randic_vdel_lt G v hv4
  -- distances in `G - v` dominate those in `G`
  have hHz1 : (vdel G v).degree z = 1 := by
    have := vdel_degree G v z hzv; rw [if_neg hzadjv] at this; omega
  have hdomin : ∀ x y, x ≠ v → y ≠ v → G.dist x y ≤ (vdel G v).dist x y := fun x y hx hy =>
    (hconn x y hx hy).dist_anti (vdel_le G v)
  -- eccentricities in `G - v` are at least `rad G`
  have hmain : ∀ a : {x // x ∈ (univ.erase v)}, a.1 ≠ z → rad G ≤ ecc (subG (vdel G v) (univ.erase v)) a := by
    intro a haz
    have hav : a.1 ≠ v := by have := a.2; simp only [Finset.mem_erase] at this; exact this.1
    obtain ⟨y0, hy0⟩ := exists_dist_eq_ecc G a.1
    have hrad := rad_le_ecc G a.1
    have key : ∃ y, y ≠ v ∧ ecc G a.1 ≤ G.dist a.1 y := by
      by_cases hy0v : y0 = v
      · refine ⟨z, hzv, ?_⟩
        rw [← hy0, hy0v]
        have h1 := leaf_dist G hc hz1 hsz.symm a.1 haz
        have h2 := hc.dist_triangle (u := a.1) (v := s) (w := v)
        have h3 : G.dist s v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvs.symm
        have e1 : G.dist a.1 z = G.dist z a.1 := SimpleGraph.dist_comm
        have e2 : G.dist a.1 s = G.dist s a.1 := SimpleGraph.dist_comm
        omega
      · exact ⟨y0, hy0v, le_of_eq hy0.symm⟩
    obtain ⟨y, hyv, hy⟩ := key
    have hyS : y ∈ (univ.erase v) := by simp [hyv]
    have := dist_le_ecc (subG (vdel G v) (univ.erase v)) a ⟨y, hyS⟩
    rw [dist_subG hS'] at this
    change (vdel G v).dist a.1 y ≤ _ at this
    have := hdomin a.1 y hav hyv
    omega
  have hall : ∀ a : {x // x ∈ (univ.erase v)}, rad G ≤ ecc (subG (vdel G v) (univ.erase v)) a := by
    intro a
    by_cases haz : a.1 = z
    · have hs := hmain ⟨s, hsS⟩ (fun h => hzs h.symm)
      obtain ⟨y, hy⟩ := exists_dist_eq_ecc (subG (vdel G v) (univ.erase v)) ⟨s, hsS⟩
      have hzdeg : (subG (vdel G v) (univ.erase v)).degree ⟨z, hzS⟩ = 1 := by rw [subG_degree hS']; exact hHz1
      have hzsadj : (subG (vdel G v) (univ.erase v)).Adj ⟨z, hzS⟩ ⟨s, hsS⟩ := ⟨hsz.symm, hzv, hsv⟩
      have ha : a = ⟨z, hzS⟩ := Subtype.ext haz
      rw [ha]
      by_cases hyz : y = ⟨z, hzS⟩
      · have h1 : (subG (vdel G v) (univ.erase v)).dist ⟨s, hsS⟩ ⟨z, hzS⟩ = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hzsadj.symm
        have h2 := dist_le_ecc (subG (vdel G v) (univ.erase v)) ⟨z, hzS⟩ ⟨s, hsS⟩
        have h3 : (subG (vdel G v) (univ.erase v)).dist ⟨z, hzS⟩ ⟨s, hsS⟩ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hzsadj
        rw [hyz, h1] at hy
        omega
      · have hl := leaf_dist (subG (vdel G v) (univ.erase v)) hH'c hzdeg hzsadj y hyz
        have := dist_le_ecc (subG (vdel G v) (univ.erase v)) ⟨z, hzS⟩ y
        omega
    · exact hmain a haz
  have hle : rad G ≤ rad (subG (vdel G v) (univ.erase v)) := le_rad _ _ hall
  have hle' : (rad G : ℝ) ≤ rad (subG (vdel G v) (univ.erase v)) := by exact_mod_cast hle
  linarith


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A vertex strictly closer to `x` than `v` reaches `x` avoiding `v`. -/
lemma avoid_reach (hc : G.Connected) (v x : V) :
    ∀ n t, G.dist t x = n → n < G.dist v x → (vdel G v).Reachable t x := by
  intro n
  induction n with
  | zero =>
    intro t ht _
    have : t = x := by
      rwa [SimpleGraph.Reachable.dist_eq_zero_iff (hc t x)] at ht
    rw [this]
  | succ n ih =>
    intro t ht hlt
    obtain ⟨t', htt', ht'⟩ := exists_adj_dist_pred G hc t x n ht
    have htv : t ≠ v := by intro h; rw [h] at ht; omega
    have ht'v : t' ≠ v := by intro h; rw [h] at ht'; omega
    exact (SimpleGraph.Adj.reachable (G := vdel G v) ⟨htt', htv, ht'v⟩).trans (ih t' ht' (by omega))

/-- Separation: if `x, y` lie in different components of `G - v`, every `x`–`y` path goes
through `v`. -/
lemma sep_dist (hc : G.Connected) (v : V) :
    ∀ n x y, G.dist x y = n → x ≠ v → y ≠ v → ¬ (vdel G v).Reachable x y →
      G.dist x v + G.dist v y ≤ n := by
  intro n
  induction n with
  | zero =>
    intro x y hn _ _ hr
    have : x = y := by rwa [SimpleGraph.Reachable.dist_eq_zero_iff (hc x y)] at hn
    exact absurd (this ▸ SimpleGraph.Reachable.refl _) hr
  | succ n ih =>
    intro x y hn hxv hyv hr
    obtain ⟨x', hxx', hx'⟩ := exists_adj_dist_pred G hc x y n hn
    have h1 : G.dist x x' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxx'
    by_cases hx'v : x' = v
    · subst hx'v
      have : G.dist x x' = 1 := h1
      omega
    · have hr' : ¬ (vdel G v).Reachable x' y := fun h =>
        hr ((SimpleGraph.Adj.reachable (G := vdel G v) ⟨hxx', hxv, hx'v⟩).trans h)
      have := ih x' y hx' hx'v hyv hr'
      have := hc.dist_triangle (u := x) (v := x') (w := v)
      omega

/-- Removing a leaf `z`: if every eccentricity (`x ≠ z`) is attained away from `z`, then
`rad(G - z) ≥ rad(G)`. -/
lemma rad_le_rad_leafdel [Nonempty V] (hc : G.Connected) (z s : V) (hz : G.degree z = 1)
    (hzs : G.Adj z s) (hne : (univ.erase z).Nonempty)
    (hecc : ∀ x, x ≠ z → ∃ y, y ≠ z ∧ ecc G x ≤ G.dist x y) :
    ∃ _ : Nonempty {x // x ∈ univ.erase z}, rad G ≤ rad (subG (vdel G z) (univ.erase z)) := by
  have hS' : ∀ x y, (vdel G z).Adj x y → y ∈ univ.erase z := by
    intro x y h; simp [h.2.2]
  -- `G - z` is connected: a shortest path between two vertices `≠ z` avoids `z`
  have hreach : ∀ x y, x ≠ z → y ≠ z → (vdel G z).Reachable x y := by
    intro x y hx hy
    by_cases hxy : G.dist x y < G.dist z y
    · exact avoid_reach G hc z y _ x rfl hxy
    · push Not at hxy
      -- then the path from `x` to `y` is not longer through `z`; go via `s`
      have hl := leaf_dist G hc hz hzs y hy
      have hl' := leaf_dist G hc hz hzs x hx
      have hsy : G.dist s y < G.dist z y := by omega
      have hsx : G.dist s x < G.dist z x := by omega
      have hsv : s ≠ z := fun h => G.loopless.irrefl z (h ▸ hzs)
      exact (avoid_reach G hc z x _ s rfl hsx).symm.trans (avoid_reach G hc z y _ s rfl hsy)
  have hne' : Nonempty {x // x ∈ univ.erase z} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine ⟨hne', le_rad _ _ (fun a => ?_)⟩
  have haz : a.1 ≠ z := by have := a.2; simp only [Finset.mem_erase] at this; exact this.1
  obtain ⟨y, hyz, hy⟩ := hecc a.1 haz
  have hyS : y ∈ univ.erase z := by simp [hyz]
  have h1 := dist_le_ecc (subG (vdel G z) (univ.erase z)) a ⟨y, hyS⟩
  rw [dist_subG hS'] at h1
  change (vdel G z).dist a.1 y ≤ _ at h1
  have h2 := (hreach a.1 y haz hyz).dist_anti (vdel_le G z)
  have h3 := rad_le_ecc G a.1
  omega

end


section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Key step of Lemma 18 (iii): if `G - v` is disconnected (`x`, `w` in different components),
the component of `w` contains a core vertex at distance `≥ 2` from `v`. -/
lemma far_core_in_component (hc : G.Connected) (v x w : V) (hvcore : IsCore G v)
    (hv4 : G.degree v = 4) (hv0 : leafCnt G v = 0)
    (h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card)
    (hbr : ∀ u u', IsCore G u → IsCore G u' → G.Adj u u' → (del G u u').Connected)
    (hleafnbr : ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t)
    (hxv : x ≠ v) (hwv : w ≠ v) (hxw : ¬ (vdel G v).Reachable x w) :
    ∃ y, IsCore G y ∧ (vdel G v).Reachable w y ∧ 2 ≤ G.dist v y := by
  -- neighbours of `v` are core
  have hnbcore : ∀ u, G.Adj v u → IsCore G u := by
    intro u hu
    by_contra hnc
    have : 0 < leafCnt G v := by
      unfold leafCnt
      exact Finset.card_pos.mpr ⟨u, by simp [hu, hnc]⟩
    omega
  by_contra hcon
  push Not at hcon
  -- every core vertex in the component of `w` is adjacent to `v`
  have hadj : ∀ y, IsCore G y → (vdel G v).Reachable w y → G.Adj v y := by
    intro y hy hr
    have hlt := hcon y hy hr
    have hyv : y ≠ v := by
      intro h; subst h
      -- `w` reaches `v` in `G - v`: impossible unless `w = v`
      obtain ⟨p⟩ := hr
      cases hp : p.reverse with
      | nil => exact hwv rfl
      | cons h _ => exact h.2.1 rfl
    have hpos : G.dist v y ≠ 0 := by
      rw [Ne, SimpleGraph.Reachable.dist_eq_zero_iff (hc v y)]; exact fun h => hyv h.symm
    have : G.dist v y = 1 := by omega
    exact SimpleGraph.dist_eq_one_iff_adj.mp this
  -- a core vertex `k0` in the component of `w`
  obtain ⟨k0, hk0core, hk0r⟩ : ∃ k0, IsCore G k0 ∧ (vdel G v).Reachable w k0 := by
    by_cases hwc : IsCore G w
    · exact ⟨w, hwc, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨t, hwt, htc⟩ := hleafnbr w hwc
      have htv : t ≠ v := by
        intro h; subst h
        exact hwc (hnbcore w hwt.symm)
      exact ⟨t, htc, SimpleGraph.Adj.reachable (G := vdel G v) ⟨hwt, hwv, htv⟩⟩
  have hk0v : G.Adj v k0 := hadj k0 hk0core hk0r
  have hk0ne : k0 ≠ v := fun h => G.loopless.irrefl v (h ▸ hk0v)
  -- `A` = `k0` and its core neighbours other than `v`: at least 3 neighbours of `v` in the component
  set A := insert k0 ((coreNbr G k0).erase v) with hA
  have hAcard : 3 ≤ A.card := by
    have hnot : k0 ∉ (coreNbr G k0).erase v := by
      intro h; unfold coreNbr at h; simp at h
    rw [hA, Finset.card_insert_of_notMem hnot]
    have := h3 k0 hk0core
    have := Finset.pred_card_le_card_erase (s := coreNbr G k0) (a := v)
    omega
  have hAr : ∀ y ∈ A, (vdel G v).Reachable w y ∧ G.Adj v y := by
    intro y hy
    rw [hA, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact ⟨hk0r, hk0v⟩
    · rw [Finset.mem_erase] at hy
      unfold coreNbr at hy
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      have hr : (vdel G v).Reachable w y :=
        hk0r.trans (SimpleGraph.Adj.reachable (G := vdel G v) ⟨hy.2.1, hk0ne, hy.1⟩)
      exact ⟨hr, hadj y hy.2.2 hr⟩
  -- a neighbour `t1` of `v` in the component of `x`
  have hdvx : G.dist v x ≠ 0 := by
    rw [Ne, SimpleGraph.Reachable.dist_eq_zero_iff (hc v x)]; exact fun h => hxv h.symm
  obtain ⟨t1, hvt1, ht1⟩ := exists_adj_dist_pred G hc v x (G.dist v x - 1) (by omega)
  have ht1x : (vdel G v).Reachable t1 x := avoid_reach G hc v x _ t1 ht1 (by omega)
  have ht1A : t1 ∉ A := by
    intro h; exact hxw (ht1x.symm.trans (hAr t1 h).1.symm)
  -- so the neighbours of `v` are exactly `t1` and `A`
  have hsub : insert t1 A ⊆ G.neighborFinset v := by
    intro y hy; rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · simpa using hvt1
    · simpa using (hAr y hy).2
  have hcardN : (insert t1 A).card = (G.neighborFinset v).card := by
    apply le_antisymm (Finset.card_le_card hsub)
    rw [Finset.card_insert_of_notMem ht1A, SimpleGraph.card_neighborFinset_eq_degree, hv4]
    omega
  have heqN : insert t1 A = G.neighborFinset v := Finset.eq_of_subset_of_card_le hsub hcardN.ge
  -- the edge `v t1` is a bridge
  have hD := hbr v t1 hvcore (hnbcore t1 hvt1) hvt1
  have hdD : (del G v t1).dist v x ≠ 0 := by
    rw [Ne, SimpleGraph.Reachable.dist_eq_zero_iff (hD v x)]; exact fun h => hxv h.symm
  obtain ⟨t2, hvt2, ht2⟩ := exists_adj_dist_pred (del G v t1) hD v x ((del G v t1).dist v x - 1) (by omega)
  have ht2x : (vdel (del G v t1) v).Reachable t2 x :=
    avoid_reach (del G v t1) hD v x _ t2 ht2 (by omega)
  have ht2x' : (vdel G v).Reachable t2 x :=
    ht2x.mono (show vdel (del G v t1) v ≤ vdel G v from
      fun a b h => ⟨((del_adj G v t1 a b).mp h.1).1, h.2.1, h.2.2⟩)
  have hvt2G : G.Adj v t2 := ((del_adj G v t1 v t2).mp hvt2).1
  have ht2ne : t2 ≠ t1 := by
    intro h; exact ((del_adj G v t1 v t2).mp hvt2).2 (by rw [h])
  have ht2mem : t2 ∈ insert t1 A := by rw [heqN]; simpa using hvt2G
  rw [Finset.mem_insert] at ht2mem
  rcases ht2mem with h | h
  · exact ht2ne h
  · exact hxw (ht2x'.symm.trans (hAr t2 h).1.symm)


/-- Lemma 18: under the conclusions of Theorem 2 (case with leaves), a core vertex of degree 4
has a leaf. The hypothesis `hleafcrit` says that deleting any leaf lowers the radius. -/
theorem lemma18 (ilic : IlicStatement) [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (heq : randic G = rad G) (v : V) (hvcore : IsCore G v)
    (hv4 : G.degree v = 4)
    (h4 : ∀ u, IsCore G u → 4 ≤ G.degree u)
    (h3 : ∀ u, IsCore G u → 3 ≤ (coreNbr G u).card)
    (hbr : ∀ u u', IsCore G u → IsCore G u' → G.Adj u u' → (del G u u').Connected)
    (hleafnbr : ∀ y, ¬ IsCore G y → ∃ t, G.Adj y t ∧ IsCore G t)
    (hleafcrit : ∀ z, G.degree z = 1 → ∀ _ : Nonempty {x // x ∈ univ.erase z},
      rad (subG (vdel G z) (univ.erase z)) < rad G) :
    1 ≤ leafCnt G v := by
  by_contra hlt
  push Not at hlt
  have hv0 : leafCnt G v = 0 := by omega
  have hnbcore : ∀ u, G.Adj v u → IsCore G u := by
    intro u hu
    by_contra hnc
    have : 0 < leafCnt G v := by
      unfold leafCnt
      exact Finset.card_pos.mpr ⟨u, by simp [hu, hnc]⟩
    omega
  -- (i) a neighbour `s` of minimum degree is a support vertex
  have hNne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨s, hsN, hsmin⟩ := Finset.exists_min_image (G.neighborFinset v) (fun u => G.degree u) hNne
  have hvs : G.Adj v s := by simpa using hsN
  have hscore := hnbcore s hvs
  have hs1 : 1 ≤ leafCnt G s := by
    by_contra hs0
    push Not at hs0
    have hs0' : leafCnt G s = 0 := by omega
    have hsc : ∀ y, G.Adj s y → IsCore G y := by
      intro y hy
      by_contra hnc
      have : 0 < leafCnt G s := by
        unfold leafCnt
        exact Finset.card_pos.mpr ⟨y, by simp [hy, hnc]⟩
      omega
    have hlt := randic_del_lt G v s hvs (by omega) hscore
      (fun y hy _ => hsmin y (by simpa using hy))
      (fun y hy _ => by rw [hv4]; exact h4 y (hsc y hy))
    have hle := lemma15 ilic G v s heq (hbr v s hvcore hscore hvs)
      (not_evenPath_of_degree _ v (by have := del_degree_u G v s hvs; omega))
    linarith
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < leafCnt G s by omega)
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
  obtain ⟨hsz, hznc⟩ := hz
  have hz1 : G.degree z = 1 := degree_eq_one_of_not_core G hsz hznc
  by_cases hconn : ∀ x y, x ≠ v → y ≠ v → (vdel G v).Reachable x y
  · exact lemma18_conn ilic G hc heq v s z hv4 hvs hsz hz1 (h4 s hscore) hconn
  push Not at hconn
  obtain ⟨x0, w0, hx0, hw0, hnr⟩ := hconn
  have hzv : z ≠ v := by intro h; subst h; exact hznc hvcore
  have hdvz : G.dist v z ≤ 2 :=
    SimpleGraph.dist_le (SimpleGraph.Walk.cons hvs (SimpleGraph.Walk.cons hsz SimpleGraph.Walk.nil))
  have key : ∀ x, ∃ y, y ≠ z ∧ G.dist x z ≤ G.dist x y := by
    intro x
    by_cases hxv : x = v
    · subst hxv
      obtain ⟨y, hyc, -, hy2⟩ :=
        far_core_in_component G hc x x0 w0 hvcore hv4 hv0 h3 hbr hleafnbr hx0 hw0 hnr
      exact ⟨y, fun h => hznc (h ▸ hyc), by omega⟩
    · obtain ⟨w, hwv, hxw⟩ : ∃ w, w ≠ v ∧ ¬ (vdel G v).Reachable x w := by
        by_cases h : (vdel G v).Reachable x x0
        · exact ⟨w0, hw0, fun h' => hnr (h.symm.trans h')⟩
        · exact ⟨x0, hx0, h⟩
      obtain ⟨y, hyc, hwy, hy2⟩ :=
        far_core_in_component G hc v x w hvcore hv4 hv0 h3 hbr hleafnbr hxv hwv hxw
      have hyv : y ≠ v := by intro h; subst h; simp at hy2
      have hxy : ¬ (vdel G v).Reachable x y := fun h => hxw (h.trans hwy.symm)
      have hsep := sep_dist G hc v _ x y rfl hxv hyv hxy
      have htri : G.dist x z ≤ G.dist x v + G.dist v z := hc.dist_triangle
      exact ⟨y, fun h => hznc (h ▸ hyc), by omega⟩
  have hecc : ∀ x, x ≠ z → ∃ y, y ≠ z ∧ ecc G x ≤ G.dist x y := by
    intro x hx
    obtain ⟨y', hy'⟩ := exists_dist_eq_ecc G x
    by_cases hy'z : y' = z
    · subst hy'z
      obtain ⟨y, hyz, hle⟩ := key x
      exact ⟨y, hyz, by omega⟩
    · exact ⟨y', hy'z, hy'.ge⟩
  have hne : (univ.erase z).Nonempty := ⟨v, by simp [hzv.symm]⟩
  obtain ⟨inst, hle⟩ := rad_le_rad_leafdel G hc z s hz1 hsz.symm hne hecc
  have := hleafcrit z hz1 inst
  omega

end

end RR
