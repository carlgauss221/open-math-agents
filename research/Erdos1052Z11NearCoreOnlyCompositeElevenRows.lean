import Erdos1052Z11CompositeElevenHalfDataAtTwenty
import Erdos1052Z11NearLastSmallCoreMultipliers
import Erdos1052Z11ElevenGcdResidueCheck

namespace OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11ElevenGcdResidueCheck (elevenGcdResidueCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def compositeElevenIndexProduct : ℕ := ∏ t ∈ compositeElevenHalfIndicesAtTwenty, t

def coreOnlySmallDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Check the residue after removing candidates outside the window or with
a proper small divisor. -/
def coreOnlyCompositeElevenCheck (q : ℕ) : Bool :=
  if q < 25364273089539473407 ∨ 10 ^ 45 - 36 < q then true
  else if Nat.gcd q coreOnlySmallDivisors.prod = 1 then
    elevenGcdResidueCheck compositeElevenIndexProduct q
  else true

def coreOnlyCompositeElevenRow (b c j : ℕ) : Bool :=
  (nearLastSmallMultipliersAtPower b c j).all fun M => coreOnlyCompositeElevenCheck (M - 1)

private theorem even_rows_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (List.range 22).all (fun i => coreOnlyCompositeElevenRow b c (2 * i)) = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

theorem core_only_composite_eleven_row_checked {b c j : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hj : j ≤ 42) (hp : j % 2 = 0) : coreOnlyCompositeElevenRow b c j = true := by
  have hIndex : j / 2 ∈ List.range 22 := List.mem_range.mpr (by omega)
  have hEq : 2 * (j / 2) = j := by omega
  have hRow := List.all_eq_true.mp (even_rows_checked hb hc) (j / 2) hIndex
  rwa [hEq] at hRow

#print axioms core_only_composite_eleven_row_checked

end OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows
