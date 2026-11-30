import Erdos1052Z11SingleSophieBinaryPairBridge

namespace OMA.Erdos1052Z11NearFourBinaryIndexCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (nearBinaryHalfIndices7851 nearElevenHalfIndices15669)
open OMA.Erdos1052Z11SupportIndexLists
  (nearBinaryIndexList near_binary_index_list_eq nearElevenIndexList
    near_eleven_index_list_eq near_eleven_index_list_nodup)
open OMA.Erdos1052Z11SupportIndexPairCounting (countPairRows)
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs (nearFiveLargeHalfIndexPairs)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
  (restrictHalfIndexPairs nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def nearSingleSophieFourBinaryIndices : Finset ℕ :=
  nearBinaryHalfIndices7851.filter (fun s => s ≤ 2659)

def nearSingleSophieFourBinaryIndexList : List ℕ := [2557, 2591, 2657, 2659]

theorem near_single_sophie_four_binary_index_list_eq :
    nearSingleSophieFourBinaryIndexList.toFinset = nearSingleSophieFourBinaryIndices := by
  calc
    _ = (nearBinaryIndexList.filter (fun s => decide (s ≤ 2659))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      near_binary_index_list_eq, nearSingleSophieFourBinaryIndices]

theorem near_single_sophie_four_binary_index_list_nodup : nearSingleSophieFourBinaryIndexList.Nodup := by
  decide +kernel

theorem near_single_sophie_four_binary_index_count : nearSingleSophieFourBinaryIndices.card = 4 :=
  (congrArg Finset.card near_single_sophie_four_binary_index_list_eq.symm).trans
    (List.toFinset_card_of_nodup near_single_sophie_four_binary_index_list_nodup)

private theorem near_four_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 2659)).card =
      countPairRows nearSingleSophieFourBinaryIndexList nearElevenIndexList 213949997 cap lower :=
  filtered_supported_count_of_formula (pairs := nearFiveLargeHalfIndexPairs)
    (B := nearBinaryHalfIndices7851) (E := nearElevenHalfIndices15669)
    (binary := nearSingleSophieFourBinaryIndexList) (eleven := nearElevenIndexList)
    (cut := 2659) (offset := 213949997) (cap := cap) (lower := lower)
    rfl (near_single_sophie_four_binary_index_list_eq.trans rfl) near_eleven_index_list_eq
    near_single_sophie_four_binary_index_list_nodup near_eleven_index_list_nodup

/-- Exact pair counts for the two close support cases at the four-index cutoff. -/
theorem near_single_sophie_four_binary_pair_counts :
    (nearTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 2659)).card = 995 ∧
    (nearThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 2659)).card = 979 := by
  have hTwo : countPairRows nearSingleSophieFourBinaryIndexList nearElevenIndexList 213949997 21034
      (fun s => 2 * s - s / 2 - 1870) = 995 := by decide +kernel
  have hThree : countPairRows nearSingleSophieFourBinaryIndexList nearElevenIndexList 213949997 20608
      (fun s => 2 * s - 1859) = 979 := by decide +kernel
  unfold nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs
  exact ⟨(near_four_supported_count 21034 (fun s => 2 * s - s / 2 - 1870)).trans hTwo,
    (near_four_supported_count 20608 (fun s => 2 * s - 1859)).trans hThree⟩

#print axioms near_single_sophie_four_binary_index_list_eq
#print axioms near_single_sophie_four_binary_index_count
#print axioms near_single_sophie_four_binary_pair_counts

end OMA.Erdos1052Z11NearFourBinaryIndexCatalogs
