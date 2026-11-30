import Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
import Erdos1052Z11FarSmallBinaryMultiplierData

namespace OMA.Erdos1052Z11FarSmallBinaryCoreOrderChecks

open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs (farSingleSophieTwoBinaryIndexList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500

private theorem common_core_check : smallCoreListCheck farSmallBinaryCommonMultipliers = true := by
  decide +kernel

private theorem first_only_core_check :
    smallCoreListCheck farSmallBinaryFirstOnlyMultipliers = true := by
  decide +kernel

private theorem second_only_core_check :
    smallCoreListCheck farSmallBinarySecondOnlyMultipliers = true := by
  decide +kernel

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    smallCoreListCheck (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList
  apply small_core_list_check_append common_core_check
  split
  · exact first_only_core_check
  · exact second_only_core_check

/-- A pure-core candidate in the small far exterior range does not divide
the binary seed once its successor has the required order. -/
theorem far_small_binary_core_not_dvd {b s M j : ℕ} (hb : b ∈ partners)
    (hs : s ∈ farSingleSophieTwoBinaryIndexList) (hM : M ∈ farSmallBinaryCoreMultiplierList b)
    (hj : j ≤ 42) (hLo : 58922351164924629223 ≤ 2 * 11 ^ j * M - 1)
    (hHi : 2 * 11 ^ j * M - 1 < 10 ^ 45)
    (hOrder : (4 * s) ∣ (2 * 11 ^ j * M - 1) - 1) :
    ¬ (2 * 11 ^ j * M - 1) ∣ 2 ^ (2 * s) + 1 :=
  result_of_small_core_list_check (core_list_check hb) hs hM hj hLo hHi hOrder

#print axioms far_small_binary_core_not_dvd

end OMA.Erdos1052Z11FarSmallBinaryCoreOrderChecks
