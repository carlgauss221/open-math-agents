import Erdos1052Z11NearSquareEarlyTraversal
import Erdos1052Z11NearSquareLateTraversal
import Erdos1052Z11SquareNinthGap

namespace OMA.Erdos1052Z11NearSquareTraversal

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearSquareLateTraversal (squareAtSixth)
open OMA.Erdos1052Z11SquareNinthGap (squareNinthGapCheck)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

/-- Check the suffix of a fixed first five entries. -/
def squareAtFifth (b c p q r s t : ℕ) (R5 : ℕ × ℕ) : Bool :=
  (squareSixthChoices b c p q r s t R5).all fun u =>
    squareAtSixth squareNinthGapCheck b c u [p,q,r,s,t,u] (extendProducts R5 u)

def squareAtFourth (b c p q r s : ℕ) (R4 : ℕ × ℕ) : Bool :=
  (squareFifthChoices b c p q r s R4).all fun t =>
    squareAtFifth b c p q r s t (extendProducts R4 t)

def squareHeadFourthCheck (b c : ℕ) (head : ℕ × ℕ × ℕ) (s : ℕ) : Bool :=
  let (p,q,r) := head
  squareAtFourth b c p q r s (nearPrefixProducts b c [p,q,r,s])

def squareHeadCheck (b c : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let (p,q,r) := head
  (squareFourthChoices b c p q r (nearPrefixProducts b c [p,q,r])).all
    (squareHeadFourthCheck b c head)

def squareProfileCheck (b c : ℕ) : Bool :=
  (squareHeads b c).all (squareHeadCheck b c)

theorem square_suffix_of_profile_check {b c p q r s t u : ℕ}
    (hProfile : squareProfileCheck b c = true) (hHead : (p,q,r) ∈ squareHeads b c)
    (hs : s ∈ squareFourthChoices b c p q r (nearPrefixProducts b c [p,q,r]))
    (ht : t ∈ squareFifthChoices b c p q r s (nearPrefixProducts b c [p,q,r,s]))
    (hu : u ∈ squareSixthChoices b c p q r s t (nearPrefixProducts b c [p,q,r,s,t])) :
    squareAtSixth squareNinthGapCheck b c u [p,q,r,s,t,u]
      (nearPrefixProducts b c [p,q,r,s,t,u]) = true := by
  have hHeadCheck := List.all_eq_true.mp hProfile (p,q,r) hHead
  have hFourth := List.all_eq_true.mp hHeadCheck s hs
  have hFifth := List.all_eq_true.mp hFourth t ht
  exact List.all_eq_true.mp hFifth u hu

end OMA.Erdos1052Z11NearSquareTraversal
