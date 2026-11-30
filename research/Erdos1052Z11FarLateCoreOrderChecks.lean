import Erdos1052Z11FarLateCoreOrderFirst
import Erdos1052Z11FarLateCoreOrderSecond

namespace OMA.Erdos1052Z11FarLateCoreOrderChecks

open OMA.Erdos1052Z11FarFourBinaryIndexCatalogs (farSingleSophieFourBinaryIndexList)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarLateCoreOrderArithmetic

private theorem core_list_checks {b : ℕ} (hb : b ∈ partners) :
    pureCoreListCheck (farLateCoreMultiplierList b) = true ∧
    coreEighthListCheck (farLateCoreMultiplierList b) = true := by
  have hCases : ∀ b ∈ partners, b = 57541523965341613 ∨ b = 57541523968855453 := by
    decide +kernel
  rcases hCases b hb with rfl | rfl
  · exact ⟨first_pure_core_check, first_core_eighth_check⟩
  · exact ⟨second_pure_core_check, second_core_eighth_check⟩

/-- A late exterior prime supported entirely by the far core cannot have a
binary order from the four-index catalog. -/
theorem far_late_core_order_check {b s M j : ℕ} (hb : b ∈ partners)
    (hs : s ∈ farSingleSophieFourBinaryIndexList) (hM : M ∈ farLateCoreMultiplierList b)
    (hj : j ≤ 27) (hLo : 5 < 2 * 11 ^ j * M - 1)
    (hHi : 2 * 11 ^ j * M - 1 < 18 * 10 ^ 28) :
    ¬ (4 * s) ∣ (2 * 11 ^ j * M - 1) - 1 :=
  result_of_pure_core_list_check (core_list_checks hb).1 hs hM hj hLo hHi

/-- If the ninth exterior candidate is supplied by an eighth candidate
supported entirely by the far core, it is not a divisor of the binary seed. -/
theorem far_ninth_of_eighth_core_not_dvd_binary {b s M a j k : ℕ} (hb : b ∈ partners)
    (hs : s ∈ farSingleSophieFourBinaryIndexList) (hM : M ∈ farLateCoreMultiplierList b)
    (ha : 1 ≤ a) (haHi : a ≤ 93) (hj : j ≤ 26) (hjY : k ≤ 8)
    (hLoW : 58922351164924629223 ≤ 2 ^ a * 11 ^ j * M - 1)
    (hHiW : 2 ^ a * 11 ^ j * M - 1 < 11 * 10 ^ 27)
    (hHiY : 2 * 11 ^ k * (2 ^ a * 11 ^ j * M - 1) - 1 < 18 * 10 ^ 28)
    (hOrder : (4 * s) ∣ (2 * 11 ^ k * (2 ^ a * 11 ^ j * M - 1) - 1) - 1) :
    ¬ (2 * 11 ^ k * (2 ^ a * 11 ^ j * M - 1) - 1) ∣ 2 ^ (2 * s) + 1 :=
  result_of_core_eighth_list_check (core_list_checks hb).2 hs hM ha haHi hj hjY
    hLoW hHiW hHiY hOrder

#print axioms far_late_core_order_check
#print axioms far_ninth_of_eighth_core_not_dvd_binary

end OMA.Erdos1052Z11FarLateCoreOrderChecks
