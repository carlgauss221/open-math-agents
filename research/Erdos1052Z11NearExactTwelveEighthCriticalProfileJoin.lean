import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

theorem verified_all_append {α : Type} {xs ys : List α} {test : α → Bool}
    (hx : xs.all test = true) (hy : ys.all test = true) :
    (xs ++ ys).all test = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
