import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

theorem verified_adjacent_slices {α : Type} {xs : List α} {test : α → Bool} {i n m : ℕ}
    (hLeft : (((xs.drop i).take n).all test) = true)
    (hRight : (((xs.drop (i+n)).take m).all test) = true) :
    (((xs.drop i).take (n+m)).all test) = true := by
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

theorem verified_singleton_slice {α : Type} {xs : List α} {test : α → Bool} {i : ℕ} {x : α}
    (hSlice : (xs.drop i).take 1 = [x]) (hValue : test x = true) :
    (((xs.drop i).take 1).all test) = true := by
  rw [hSlice]
  simp only [List.all_cons, List.all_nil, hValue, Bool.and_self]

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
