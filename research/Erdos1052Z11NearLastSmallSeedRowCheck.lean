import Erdos1052Z11NearLastSmallParentProducts
import Erdos1052Z11NearEighteenBinaryPrefixData
import Erdos1052Z11ElevenGcdResidueCheck
import Erdos1052Z11ElevenIndexWheelProduct

namespace OMA.Erdos1052Z11NearLastSmallSeedRowCheck

open scoped BigOperators
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor nearLastSmallParentProducts)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (evenSeedGcdResidueCheck elevenGcdResidueCheck even_seed_not_dvd_of_gcd_residue_check
    eleven_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11ElevenIndexWheelProduct
  (elevenHalfIndexWheelProduct eleven_half_index_wheel_product_odd eleven_half_index_dvd_wheel_product)
open private indexProduct index_product_eq index_product_odd from Erdos1052Z11NearEighteenBinaryPrefixData

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

private def smallDivisorList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

private def smallDivisorProduct : ℕ := smallDivisorList.prod

private theorem coprime_small_product {q : ℕ} (hq : q.Prime) (hFloor : exteriorFloor ≤ q) :
    Nat.gcd q smallDivisorProduct = 1 := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hDvd
  obtain ⟨d, hd, hdvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hDvd
  obtain ⟨hPos, hSmall⟩ := (by decide +kernel :
    ∀ d ∈ smallDivisorList, 0 < d ∧ d < exteriorFloor) d hd
  exact hSmall.not_ge (hFloor.trans (Nat.le_of_dvd hPos hdvd))

/-- Use the cheap bounded divisors first, followed by one modular
exponent for each seed. -/
def nearLastSmallSeedCheck (q : ℕ) : Bool :=
  if q < exteriorFloor then true
  else if Nat.gcd q smallDivisorProduct = 1 then
    evenSeedGcdResidueCheck 2 66 indexProduct q &&
      elevenGcdResidueCheck elevenHalfIndexWheelProduct q
  else true

theorem not_dvd_either_seed_of_last_small_check {q s t : ℕ}
    (hq : q.Prime) (hFloor : exteriorFloor ≤ q) (hsOdd : Odd s)
    (hs : s ∈ nearEighteenBinaryHalfIndices) (htLo : 191 ≤ t) (htHi : t ≤ 62317)
    (ht : t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2)
    (hCheck : nearLastSmallSeedCheck q = true) :
    (¬ q ∣ 2 ^ (2 * s) + 1) ∧ (¬ q ∣ 1 + 11 ^ (2 * t)) := by
  rw [nearLastSmallSeedCheck, if_neg hFloor.not_gt, if_pos (coprime_small_product hq hFloor)] at hCheck
  obtain ⟨hBinary, hEleven⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨htOdd, htDvd⟩ := eleven_half_index_dvd_wheel_product htLo htHi ht
  have hsDvd : s ∣ indexProduct := index_product_eq ▸ List.dvd_prod hs
  have hFive : (2 : ℕ) ^ 2 + 1 < q := (by decide : 2 ^ 2 + 1 < exteriorFloor).trans_le hFloor
  have h122 : 122 < q := (by decide : 122 < exteriorFloor).trans_le hFloor
  exact ⟨by simpa only [Nat.add_comm] using
    even_seed_not_dvd_of_gcd_residue_check hq (by decide) hFive index_product_odd hsOdd hsDvd hBinary,
    eleven_seed_not_dvd_of_gcd_residue_check hq h122 eleven_half_index_wheel_product_odd
      htOdd htDvd hEleven⟩

/-- Check the bounded multipliers at a single eleven exponent. -/
def nearLastSmallSeedRows (b c j : ℕ) : Bool :=
  (nearLastSmallMultipliersAtPower b c j).all fun m =>
    (nearLastSmallParentProducts m).all fun d => nearLastSmallSeedCheck (m * d - 1)

theorem near_last_small_seed_check_of_checked_rows {b c j m d q : ℕ}
    (hCheck : nearLastSmallSeedRows b c j = true)
    (hM : m ∈ nearLastSmallMultipliersAtPower b c j)
    (hD : d ∈ nearLastSmallParentProducts m) (hEq : q + 1 = m * d) :
    nearLastSmallSeedCheck q = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hM) d hD
  rwa [show m * d - 1 = q by omega] at h

#print axioms not_dvd_either_seed_of_last_small_check
#print axioms near_last_small_seed_check_of_checked_rows

end OMA.Erdos1052Z11NearLastSmallSeedRowCheck
