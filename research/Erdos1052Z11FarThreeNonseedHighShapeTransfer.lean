import Erdos1052Z11FarThreeNonseedHighShapeCheck
import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeTraversal
import Erdos1052Z11FarShortCappedPowers
import Erdos1052Z11FarShortElevenPrimeSeedShapes

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeTransfer

open OMA.Erdos1052Z11FarThreeNonseedHighShapeCheck
  (highElevenMultiplierCheck high_eleven_shape_not_dvd_of_multiplier_check)
open OMA.Erdos1052Z11FarThreeNonseedElevenCatalog (farThreeNonseedElevenHalves)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal
  (nestedFreeShapeCheck baseAndNestedShapeCheck coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues far_short_earlier_value_mem)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (FarShortBaseMultiplier FarShortPrimeSmallSeedShape farShortSingleFreeMultipliers)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def highElevenCoreShapeCheck (b : ℕ) (bases : List ℕ) : Bool :=
  coreChecksWithFree (farShortSingleFreeMultipliers b) bases

def highElevenCatalogShapeCheck (b : ℕ) (catalog : List ℕ) : Bool :=
  catalogChecksWithFree (farShortSingleFreeMultipliers b) catalog

theorem high_shape_core_inputs_eq {b : ℕ} (hb : b ∈ partners) :
    highCoreInputs b = farSmallBinaryCoreMultiplierList b := by
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl <;> decide +kernel

theorem high_shape_free_inputs_eq {b : ℕ} (hb : b ∈ partners) :
    highFreeInputs b = farShortSingleFreeMultipliers b := by
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl <;> decide +kernel

theorem high_shape_catalog_inputs_eq : highCatalogPredecessors = farNinePrimeList := by
  decide +kernel

private theorem predecessor_gcd_eq_one {z : ℕ} (hFloor : 58922351164924629223 ≤ z)
    (hPrime : z.Prime) : z.gcd 5431526412865007455 = 1 := by
  apply hPrime.coprime_iff_not_dvd.mpr
  intro hDvd
  have hLe := Nat.le_of_dvd (by decide : (0 : ℕ) < 5431526412865007455) hDvd
  omega

private theorem base_and_nested_checks_of_shape {b M : ℕ}
    (hCore : highElevenCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalog : highElevenCatalogShapeCheck b farNinePrimeList = true)
    (hBase : FarShortBaseMultiplier b M) (hFit : 2 * M ≤ 10 ^ 34 + 1) :
    highElevenMultiplierCheck 32 M = true ∧ (earlierValues M).all (nestedFreeShapeCheck (farShortSingleFreeMultipliers b)) = true := by
  have hCheck : baseAndNestedShapeCheck (farShortSingleFreeMultipliers b) M = true := by
    rcases hBase with hMem | ⟨d, hd, f, hf, rfl⟩
    · exact List.all_eq_true.mp hCore M hMem
    · exact List.all_eq_true.mp (List.all_eq_true.mp hCatalog d hd) f hf
  unfold baseAndNestedShapeCheck at hCheck
  rw [if_pos hFit] at hCheck
  exact Bool.and_eq_true_iff.mp hCheck

/-- The two finite families cover every shape with a prime predecessor in
the large eleven-index window. -/
theorem high_eleven_shape_not_dvd_of_shape_checks {b t q : ℕ}
    (hCore : highElevenCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalog : highElevenCatalogShapeCheck b farNinePrimeList = true)
    (ht : t ∈ farThreeNonseedElevenHalves) (hLo : 58922351164924629223 ≤ q)
    (hHi : q ≤ 10 ^ 34) (hOrder : 4 * t ∣ q - 1) (hShape : FarShortPrimeSmallSeedShape b q) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨j, M, hj, hq, hBase | hLater⟩ := hShape
  · have hFit : 2 * M ≤ 10 ^ 34 + 1 := calc
      _ = 2 * 1 * M := by rw [mul_one]
      _ ≤ 2 * 11 ^ j * M :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))
      _ = q + 1 := hq.symm
      _ ≤ _ := Nat.add_le_add_right hHi 1
    exact high_eleven_shape_not_dvd_of_multiplier_check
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
    exact high_eleven_shape_not_dvd_of_multiplier_check hCheck ht hj hjMax hLo hHi hOrder hq

#print axioms high_eleven_shape_not_dvd_of_shape_checks

end OMA.Erdos1052Z11FarThreeNonseedHighShapeTransfer
