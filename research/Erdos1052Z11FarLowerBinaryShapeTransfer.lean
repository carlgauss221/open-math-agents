import Erdos1052Z11FarLowerBinaryShapeCheck
import Erdos1052Z11FarThreeNonseedHighShapeTransfer
import Batteries.Tactic.OpenPrivate
import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarLowerBinaryShapeTraversal
import Erdos1052Z11FarShortCappedPowers
import Erdos1052Z11FarShortElevenPrimeSeedShapes

namespace OMA.Erdos1052Z11FarLowerBinaryShapeTransfer

open OMA.Erdos1052Z11FarLowerBinaryShapeChecks
  (lowerBinaryMultiplierCheck lower_binary_shape_not_dvd_of_multiplier_check)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarLowerBinaryShapeTraversal
  (nestedFreeShapeCheck baseAndNestedShapeCheck coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues far_short_earlier_value_mem)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (FarShortBaseMultiplier FarShortPrimeSmallSeedShape farShortSingleFreeMultipliers)

open private predecessor_gcd_eq_one from Erdos1052Z11FarThreeNonseedHighShapeTransfer

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def lowerBinaryCoreShapeCheck (b : ℕ) (bases : List ℕ) : Bool :=
  coreChecksWithFree (farShortSingleFreeMultipliers b) bases

def lowerBinaryCatalogShapeCheck (b : ℕ) (catalog : List ℕ) : Bool :=
  catalogChecksWithFree (farShortSingleFreeMultipliers b) catalog

private theorem base_and_nested_checks_of_shape {b M : ℕ}
    (hCore : lowerBinaryCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalog : lowerBinaryCatalogShapeCheck b farNinePrimeList = true)
    (hBase : FarShortBaseMultiplier b M) (hFit : 2 * M ≤ 10 ^ 34 + 1) :
    lowerBinaryMultiplierCheck 32 M = true ∧ (earlierValues M).all (nestedFreeShapeCheck (farShortSingleFreeMultipliers b)) = true := by
  have hCheck : baseAndNestedShapeCheck (farShortSingleFreeMultipliers b) M = true := by
    rcases hBase with hMem | ⟨d, hd, f, hf, rfl⟩
    · exact List.all_eq_true.mp hCore M hMem
    · exact List.all_eq_true.mp (List.all_eq_true.mp hCatalog d hd) f hf
  unfold baseAndNestedShapeCheck at hCheck
  rw [if_pos hFit] at hCheck
  exact Bool.and_eq_true_iff.mp hCheck

/-- The two finite families cover every shape with a prime predecessor in
the binary half-index catalog. -/
theorem lower_binary_shape_not_dvd_of_shape_checks {b t q : ℕ}
    (hCore : lowerBinaryCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalog : lowerBinaryCatalogShapeCheck b farNinePrimeList = true)
    (ht : t ∈ farLowerBinaryHalfIndices) (hLo : 58922351164924629223 ≤ q)
    (hHi : q ≤ 10 ^ 34) (hOrder : 4 * t ∣ q - 1) (hShape : FarShortPrimeSmallSeedShape b q) :
    ¬ q ∣ 2 ^ (2 * t) + 1 := by
  obtain ⟨j, M, hj, hq, hBase | hLater⟩ := hShape
  · have hFit : 2 * M ≤ 10 ^ 34 + 1 := calc
      _ = 2 * 1 * M := by rw [mul_one]
      _ ≤ 2 * 11 ^ j * M :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))
      _ = q + 1 := hq.symm
      _ ≤ _ := Nat.add_le_add_right hHi 1
    exact lower_binary_shape_not_dvd_of_multiplier_check
      (base_and_nested_checks_of_shape hCore hCatalog hBase hFit).1 ht hj hj hLo hHi hOrder hq
  · obtain ⟨z, f, hzLo, hzHi, ⟨a, k, base, ha, haHi, hk, hzShape, hzBase⟩,
      hf, rfl, hjMax, hzPrime, hzThree⟩ := hLater
    have hBaseFit : 2 * base ≤ 10 ^ 34 + 1 := calc
      _ = 2 * 1 * base := by rw [mul_one]
      _ ≤ 2 ^ a * 11 ^ k * base :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (by simpa only [pow_one] using Nat.pow_le_pow_right Nat.zero_lt_two ha)
          (Nat.one_le_pow _ _ (by decide)))
      _ = z + 1 := hzShape.symm
      _ ≤ _ := Nat.add_le_add_right (hzHi.trans (by decide +kernel)) 1
    have hzMem := far_short_earlier_value_mem ha haHi hk hzShape hzHi
    have hzCheck := List.all_eq_true.mp (base_and_nested_checks_of_shape hCore hCatalog hzBase hBaseFit).2 z hzMem
    unfold nestedFreeShapeCheck at hzCheck
    rw [if_pos ⟨hzLo, hzThree, predecessor_gcd_eq_one hzLo hzPrime⟩] at hzCheck
    have hCheck := List.all_eq_true.mp hzCheck f hf
    have hFit : 2 * (z * f) ≤ 10 ^ 34 + 1 := calc
      _ = 2 * 1 * (z * f) := by rw [mul_one]
      _ ≤ 2 * 11 ^ j * (z * f) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))
      _ = q + 1 := hq.symm
      _ ≤ _ := Nat.add_le_add_right hHi 1
    rw [if_pos hFit] at hCheck
    exact lower_binary_shape_not_dvd_of_multiplier_check hCheck ht hj hjMax hLo hHi hOrder hq

#print axioms lower_binary_shape_not_dvd_of_shape_checks

end OMA.Erdos1052Z11FarLowerBinaryShapeTransfer
