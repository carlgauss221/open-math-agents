import Erdos1052Z11NearEightLargePrefixTraversal
import Erdos1052Z11NearExactTwelveEighthCriticalCheckJoin
import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareFourthChoices)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

theorem near_eight_large_head_of_fourths {guard : NearEightLargePrefixGuard}
    {leaf : NearEightLargeLeaf} {b c p q r : ℕ} {base : ℕ × ℕ}
    (h : let R3 := [p,q,r].foldl extendProducts base
      (squareFourthChoices b c p q r R3).all (nearEightLargeFourthCheck guard leaf b c p q r R3)
        = true) :
    nearEightLargeHeadCheck guard leaf b c base (p,q,r) = true := by
  unfold nearEightLargeHeadCheck
  split
  · exact h
  · rfl

theorem near_eight_large_fourth_of_fifths {guard : NearEightLargePrefixGuard}
    {leaf : NearEightLargeLeaf} {b c p q r s : ℕ} {R3 : ℕ × ℕ}
    (h : nearEightLargeAtFourth guard leaf b c p q r s (extendProducts R3 s) = true) :
    nearEightLargeFourthCheck guard leaf b c p q r R3 s = true := by
  unfold nearEightLargeFourthCheck
  split
  · exact h
  · rfl

theorem near_eight_large_fifth_of_sixths {guard : NearEightLargePrefixGuard}
    {leaf : NearEightLargeLeaf} {b c p q r s t : ℕ} {R4 : ℕ × ℕ}
    (h : nearEightLargeAtFifth guard leaf b c p q r s t (extendProducts R4 t) = true) :
    nearEightLargeFifthCheck guard leaf b c p q r s R4 t = true := by
  unfold nearEightLargeFifthCheck
  split
  · exact h
  · rfl

theorem all_append_checked {α : Type} {xs ys : List α} {test : α → Bool}
    (hx : xs.all test = true) (hy : ys.all test = true) : (xs ++ ys).all test = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

#print axioms near_eight_large_head_of_fourths
#print axioms near_eight_large_fourth_of_fifths
#print axioms near_eight_large_fifth_of_sixths
#print axioms all_append_checked

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
