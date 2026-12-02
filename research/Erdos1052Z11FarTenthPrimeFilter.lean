import Erdos1052Z11FarTenthShapeData
import Erdos1052Z11CompositeElevenShortBlocks
import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTenthPrimeCandidates

open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeFloor farTenthShapeLimit)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private squarePower from Erdos1052PrimeIndexCertificates
open private not_prime_of_base_two_fermat_witness from Erdos1052Z11CompositeElevenShortBlocks
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

set_option Elab.async false

/-- The established small-divisor wheel followed by the base-two Fermat test. -/
def farTenthPrimeShapeCheck (q : ℕ) : Bool :=
  if Nat.gcd q coreOnlySmallDivisors.prod = 1 then
    decide (squarePower q 2 99 (q - 1) % q = 1 % q)
  else false

/-- Every prime in the far tenth window passes the two checked tests. -/
theorem far_tenth_prime_shape_filter {q : ℕ} (hq : q.Prime)
    (hLo : farTenthShapeFloor ≤ q) (hHi : q < farTenthShapeLimit) :
    farTenthPrimeShapeCheck q = true := by
  have hWheel := coprime_core_only_wheel hq
    ((by decide : (25364273089539473407 : ℕ) ≤ farTenthShapeFloor).trans hLo)
  have hTwo : 2 < q := (by decide : (2 : ℕ) < farTenthShapeFloor).trans_le hLo
  have hBits : q - 1 < 2 ^ 99 :=
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hHi).trans (by decide)
  have hFermat : squarePower q 2 99 (q - 1) % q = 1 % q := by
    by_contra hResidue
    exact not_prime_of_base_two_fermat_witness hTwo hBits hResidue hq
  rw [farTenthPrimeShapeCheck,if_pos hWheel,decide_eq_true hFermat]

/-- The filtered lists for the two subtrees concatenate to the filtered branch. -/
theorem filter_branch {n pivot : ℕ} {left right : CoreTree} {L R : List ℕ}
    (hLeft : left.toList.filter farTenthPrimeShapeCheck = L)
    (hRight : right.toList.filter farTenthPrimeShapeCheck = R) :
    (CoreTree.branch n pivot left right).toList.filter farTenthPrimeShapeCheck = L ++ R := by
  rw [CoreTree.toList,List.filter_append,hLeft,hRight]

#print axioms far_tenth_prime_shape_filter
#print axioms filter_branch

end OMA.Erdos1052Z11FarTenthPrimeCandidates
