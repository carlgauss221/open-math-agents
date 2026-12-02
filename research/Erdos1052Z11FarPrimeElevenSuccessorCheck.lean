import Erdos1052Z11FarTenthPrimeAvoidsSeeds
import Erdos1052Z11FarOneParentRowCheck
import Erdos1052Z11FarTwoParentRowCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates)
open OMA.Erdos1052Z11PrimeWindowDivisorProduct (elevenPrimeWindowProduct)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (evenSeedGcdResidueCheck even_seed_not_dvd_of_gcd_residue_check)
open private coreProducts from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
open private odd_of_prime_window from Erdos1052Z11FarTenthPrimeAvoidsSeeds

set_option Elab.async false

/-- Exclude a successor candidate by size, a proper small divisor, or its
residue test over the whole prime eleven half-index window. -/
def farPrimeElevenSuccessorCheck (q : ℕ) : Bool :=
  if q < 58922351164924629223 ∨ 10 ^ 45 < q then true
  else if Nat.gcd q coreOnlySmallDivisors.prod = 1 then
    evenSeedGcdResidueCheck 11 88 elevenPrimeWindowProduct.product q
  else true

theorem far_prime_eleven_successor_check_sound {q t : ℕ}
    (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hCheck : farPrimeElevenSuccessorCheck q = true) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hWheel := coprime_core_only_wheel hq
    ((by decide : (25364273089539473407 : ℕ) ≤ 58922351164924629223).trans hqLo)
  rw [farPrimeElevenSuccessorCheck,if_neg (fun h => h.elim hqLo.not_gt hqHi.not_gt),if_pos hWheel] at hCheck
  exact even_seed_not_dvd_of_gcd_residue_check hq (by decide : 0 < (11 : ℕ))
    ((by decide : (11 : ℕ) ^ 2 + 1 < 58922351164924629223).trans_le hqLo)
    elevenPrimeWindowProduct.odd (odd_of_prime_window (by decide) (by decide) ht)
    (elevenPrimeWindowProduct.covers t ht) hCheck

def farPrimeElevenCoreOnlyRow (b j : ℕ) : Bool :=
  (coreProducts b).all fun m => farPrimeElevenSuccessorCheck (2 * 11 ^ j * m - 1)

private def scale (j m : ℕ) : ℕ := 2 * 11 ^ j * m
private def successorCap : ℕ := 10 ^ 45 + 1

def farPrimeElevenOneParentRow (j m : ℕ) : Bool :=
  let factor := scale j m
  let cutoff := successorCap / factor
  farTenthPrimeCandidates.all fun a =>
    if a ≤ cutoff then farPrimeElevenSuccessorCheck (factor * a - 1) else true

def farPrimeElevenTwoParentRow (j a : ℕ) : Bool :=
  let factor := scale j a
  let cutoff := successorCap / factor
  farTenthPrimeCandidates.all fun b =>
    if a < b ∧ b ≤ cutoff then farPrimeElevenSuccessorCheck (factor * b - 1) else true

/-- Combine checked slices of the same row list. -/
theorem all_rows_of_take_drop {check : ℕ → Bool} {k : ℕ} {rows : List ℕ}
    (hTake : (rows.take k).all check = true) (hDrop : (rows.drop k).all check = true) :
    rows.all check = true := by
  calc
    _ = (rows.take k ++ rows.drop k).all check :=
      congrArg (fun xs : List ℕ => xs.all check) (List.take_append_drop k rows).symm
    _ = ((rows.take k).all check && (rows.drop k).all check) := List.all_append
    _ = true := by rw [hTake,hDrop]; rfl

#print axioms far_prime_eleven_successor_check_sound
#print axioms all_rows_of_take_drop

end OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck
