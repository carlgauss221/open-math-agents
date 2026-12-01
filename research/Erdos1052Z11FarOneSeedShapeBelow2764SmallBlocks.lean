import Erdos1052Z11FarOneSeedShapeBelow2764Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2764

/-- Join two checked slices of the earlier-exterior list. -/
theorem one_parent_check_take_drop {parents : List ℕ} {n : ℕ}
    (hTake : oneSeedParentBlockCheck (parents.take n) = true)
    (hDrop : oneSeedParentBlockCheck (parents.drop n) = true) :
    oneSeedParentBlockCheck parents = true := by
  unfold oneSeedParentBlockCheck at *
  rw [← List.take_append_drop n parents, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11FarOneSeedShapeBelow2764
