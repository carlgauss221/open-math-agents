import Erdos1052Z11SingleSophieEndpointCatalogs
import Erdos1052Z11SingleSophieBinaryPairBridge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleSophieEndpointPairCounts

open OMA.Erdos1052Z11SingleSophieEndpointCatalogs
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open private trimmed_count_from_first_eight from Erdos1052Z11SingleSophieBinaryPairNumerics
open private farTwoBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountFarTwoBinaryOneEleven
open private farThreeBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountFarThreeBinaryOneEleven
open private nearTwoBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearTwoBinaryOneEleven
open private nearThreeBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearThreeBinaryOneEleven

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem far_endpoint_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs farFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 3251)).card =
      countPairRows farSingleSophieEndpointBinaryIndexList farElevenIndexList 206599997 cap lower :=
  filtered_supported_count_of_formula (pairs := farFiveLargeHalfIndexPairs)
    (B := farBinaryHalfIndices7571) (E := farElevenHalfIndices15112)
    (binary := farSingleSophieEndpointBinaryIndexList) (eleven := farElevenIndexList)
    (cut := 3251) (offset := 206599997) (cap := cap) (lower := lower)
    rfl (far_single_sophie_endpoint_binary_index_list_eq.trans rfl) far_eleven_index_list_eq
    far_single_sophie_endpoint_binary_index_list_nodup far_eleven_index_list_nodup

private theorem near_endpoint_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 3389)).card =
      countPairRows nearSingleSophieEndpointBinaryIndexList nearElevenIndexList 213949997 cap lower :=
  filtered_supported_count_of_formula (pairs := nearFiveLargeHalfIndexPairs)
    (B := nearBinaryHalfIndices7851) (E := nearElevenHalfIndices15669)
    (binary := nearSingleSophieEndpointBinaryIndexList) (eleven := nearElevenIndexList)
    (cut := 3389) (offset := 213949997) (cap := cap) (lower := lower)
    rfl (near_single_sophie_endpoint_binary_index_list_eq.trans rfl) near_eleven_index_list_eq
    near_single_sophie_endpoint_binary_index_list_nodup near_eleven_index_list_nodup

private theorem far_first_eight :
    farSingleSophieEndpointBinaryIndexList.take 8 = farBinaryIndexList.take 8 := by
  decide +kernel

private theorem near_first_eight :
    nearSingleSophieEndpointBinaryIndexList.take 8 = nearBinaryIndexList.take 8 := by
  decide +kernel

private theorem far_two_binary_numeric_count :
    countPairRows farSingleSophieEndpointBinaryIndexList farElevenIndexList 206599997 20284
      (fun s => 2 * s - s / 2 - 1800) = 2980 :=
  trimmed_count_from_first_eight far_first_eight farTwoBinaryOneEleven_chunk0
    (show countPairRows (farSingleSophieEndpointBinaryIndexList.drop 8) farElevenIndexList
      206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 879 by decide +kernel)

private theorem far_three_binary_numeric_count :
    countPairRows farSingleSophieEndpointBinaryIndexList farElevenIndexList 206599997 19878
      (fun s => 2 * s - 1789) = 2911 :=
  trimmed_count_from_first_eight far_first_eight farThreeBinaryOneEleven_chunk0
    (show countPairRows (farSingleSophieEndpointBinaryIndexList.drop 8) farElevenIndexList
      206599997 19878 (fun s => 2 * s - 1789) = 855 by decide +kernel)

private theorem near_two_binary_numeric_count :
    countPairRows nearSingleSophieEndpointBinaryIndexList nearElevenIndexList 213949997 21034
      (fun s => 2 * s - s / 2 - 1870) = 3623 :=
  trimmed_count_from_first_eight near_first_eight nearTwoBinaryOneEleven_chunk0
    (show countPairRows (nearSingleSophieEndpointBinaryIndexList.drop 8) nearElevenIndexList
      213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 1497 by decide +kernel)

private theorem near_three_binary_numeric_count :
    countPairRows nearSingleSophieEndpointBinaryIndexList nearElevenIndexList 213949997 20608
      (fun s => 2 * s - 1859) = 3547 :=
  trimmed_count_from_first_eight near_first_eight nearThreeBinaryOneEleven_chunk0
    (show countPairRows (nearSingleSophieEndpointBinaryIndexList.drop 8) nearElevenIndexList
      213949997 20608 (fun s => 2 * s - 1859) = 1461 by decide +kernel)

/-- Exact pair counts after removing the excluded binary endpoints. -/
theorem single_sophie_endpoint_pair_counts :
    (farTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3251)).card = 2980 ∧
    (farThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3251)).card = 2911 ∧
    (nearTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3389)).card = 3623 ∧
    (nearThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3389)).card = 3547 := by
  unfold farTwoBinaryOneElevenPairs farThreeBinaryOneElevenPairs
    nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs
  exact ⟨(far_endpoint_supported_count 20284 (fun s => 2 * s - s / 2 - 1800)).trans
      far_two_binary_numeric_count,
    (far_endpoint_supported_count 19878 (fun s => 2 * s - 1789)).trans
      far_three_binary_numeric_count,
    (near_endpoint_supported_count 21034 (fun s => 2 * s - s / 2 - 1870)).trans
      near_two_binary_numeric_count,
    (near_endpoint_supported_count 20608 (fun s => 2 * s - 1859)).trans
      near_three_binary_numeric_count⟩

#print axioms single_sophie_endpoint_pair_counts

end OMA.Erdos1052Z11SingleSophieEndpointPairCounts
