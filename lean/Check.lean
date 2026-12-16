import RandicRadius

/-! Prints the axioms used by the main results. CI fails unless they are exactly the
standard ones (`propext`, `Classical.choice`, `Quot.sound`). Ilić's theorem is NOT an axiom:
it is the explicit hypothesis `RR.IlicStatement`. -/

#print axioms RR.bridgeless_two_regular
#print axioms RR.randic_del_lt
#print axioms edge_deletion
#print axioms leaf_deletion
#print axioms bridge_decrease
