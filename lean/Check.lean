import RandicRadius

/-! Prints the axioms used by the main results. CI fails unless they are exactly the
standard ones (`propext`, `Classical.choice`, `Quot.sound`). Ilić's theorem is NOT an axiom:
it is the explicit hypothesis `RR.IlicStatement`. -/

-- Main result: minimum degree ≥ 2 and R(G) = rad(G) imply G is 2-regular (a cycle).
#check @RR.main_delta_two
#print axioms RR.main_delta_two
-- Bridge theorem (minimum degree ≥ 2 version) and bridgeless case.
#print axioms RR.no_bridge
#print axioms RR.bridgeless_two_regular
#print axioms RR.randic_del_lt
#print axioms edge_deletion
#print axioms leaf_deletion
#print axioms bridge_decrease
#print axioms f_lt_half_sub
#print axioms leaf_budget_step
#print axioms section7_final
-- Section 7 at graph level (case with leaves), Ilić's theorem as hypothesis.
#print axioms RR.lemma15
#print axioms RR.randic_del_eq
#print axioms RR.sum_Aedge
#print axioms RR.T_lt_six
#print axioms RR.order_bound
#print axioms RR.order_bound2
#print axioms RR.two_mul_rad_le_card
#print axioms RR.packing
#print axioms section7_final_idx
#print axioms RR.leaf_budget_core
-- Section 7 assembled: Theorem 2 (case with leaves) and Lemma 18 as explicit hypotheses.
#check @RR.section7_assembled
#print axioms RR.section7_assembled
#print axioms RR.randic_vdel_lt
-- Lemma 18: a core vertex of degree 4 has a leaf (with the leaf-criticality hypothesis).
#print axioms RR.lemma18
-- Theorem 2 (case with leaves): leaf deletion, bridges, squares, core.
#print axioms RR.leaf_crit
#print axioms RR.leaf_unique
#print axioms RR.no_bridge'
#print axioms RR.degrees_square
#print axioms RR.core_RF
-- FULL CLASSIFICATION (hypotheses: Ilić's theorem and Besicovitch's theorem, stated explicitly).
#print RR.IlicStatement
#print RR.BesicovitchStatement
#check @RR.classification
#print axioms RR.classification
