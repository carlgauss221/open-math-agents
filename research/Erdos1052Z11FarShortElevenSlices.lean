import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

/-- Uniform slices of positive size check the full list once they cover its length. -/
theorem all_of_slices {α : Type*} {xs : List α} {check : α → Bool} {size parts : ℕ}
    (hSize : 0 < size) (hLength : xs.length ≤ size * parts)
    (hSlices : ∀ i < parts, ((xs.drop (size * i)).take size).all check = true) :
    xs.all check = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hx
  have hPart : k / size < parts := (Nat.div_lt_iff_lt_mul hSize).mpr (by
    rw [Nat.mul_comm parts size]
    exact Nat.lt_of_lt_of_le hk hLength)
  have hWithin : k % size < size := Nat.mod_lt k hSize
  have hSliceMem : x ∈ (xs.drop (size * (k / size))).take size := by
    apply List.mem_of_getElem? (i := k % size)
    rw [List.getElem?_take_of_lt hWithin, List.getElem?_drop, Nat.div_add_mod,
      List.getElem?_eq_getElem hk, hAt]
  exact List.all_eq_true.mp (hSlices (k / size) hPart) x hSliceMem

/-- Two consecutive checked slices give a checked slice of their combined size. -/
theorem all_slice_append {α : Type*} {xs : List α} {check : α → Bool} {start n m : ℕ}
    (hFirst : ((xs.drop start).take n).all check = true)
    (hSecond : ((xs.drop (start + n)).take m).all check = true) :
    ((xs.drop start).take (n + m)).all check = true := by
  rw [List.take_add, List.all_append, List.drop_drop, hFirst, hSecond]
  rfl

#print axioms all_of_slices
#print axioms all_slice_append

end OMA.Erdos1052Z11FarShortElevenSeedShapes
