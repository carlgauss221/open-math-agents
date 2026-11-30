import Erdos1052Z11SingleSophieBinaryPairBridge

namespace OMA.Erdos1052Z11FarFourBinaryIndexCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (farBinaryHalfIndices7571 farElevenHalfIndices15112)
open OMA.Erdos1052Z11SupportIndexLists
  (farBinaryIndexList far_binary_index_list_eq farElevenIndexList
    far_eleven_index_list_eq far_eleven_index_list_nodup)
open OMA.Erdos1052Z11SupportIndexPairCounting (countPairRows)
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs (farFiveLargeHalfIndexPairs)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
  (restrictHalfIndexPairs farTwoBinaryOneElevenPairs farThreeBinaryOneElevenPairs)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def farSingleSophieFourBinaryIndices : Finset ℕ :=
  farBinaryHalfIndices7571.filter (fun s => s ≤ 2659)

def farSingleSophieFourBinaryIndexList : List ℕ := [2557, 2591, 2657, 2659]

theorem far_single_sophie_four_binary_index_list_eq :
    farSingleSophieFourBinaryIndexList.toFinset = farSingleSophieFourBinaryIndices := by
  calc
    _ = (farBinaryIndexList.filter (fun s => decide (s ≤ 2659))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      far_binary_index_list_eq, farSingleSophieFourBinaryIndices]

theorem far_single_sophie_four_binary_index_list_nodup : farSingleSophieFourBinaryIndexList.Nodup := by
  decide +kernel

theorem far_single_sophie_four_binary_index_count : farSingleSophieFourBinaryIndices.card = 4 :=
  (congrArg Finset.card far_single_sophie_four_binary_index_list_eq.symm).trans
    (List.toFinset_card_of_nodup far_single_sophie_four_binary_index_list_nodup)

private theorem far_four_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs farFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 2659)).card =
      countPairRows farSingleSophieFourBinaryIndexList farElevenIndexList 206599997 cap lower :=
  filtered_supported_count_of_formula (pairs := farFiveLargeHalfIndexPairs)
    (B := farBinaryHalfIndices7571) (E := farElevenHalfIndices15112)
    (binary := farSingleSophieFourBinaryIndexList) (eleven := farElevenIndexList)
    (cut := 2659) (offset := 206599997) (cap := cap) (lower := lower)
    rfl (far_single_sophie_four_binary_index_list_eq.trans rfl) far_eleven_index_list_eq
    far_single_sophie_four_binary_index_list_nodup far_eleven_index_list_nodup

/-- Exact pair counts for the two far support cases at the four-index cutoff. -/
theorem far_single_sophie_four_binary_pair_counts :
    (farTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 2659)).card = 982 ∧
    (farThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 2659)).card = 964 := by
  have hTwo : countPairRows farSingleSophieFourBinaryIndexList farElevenIndexList 206599997 20284
      (fun s => 2 * s - s / 2 - 1800) = 982 := by decide +kernel
  have hThree : countPairRows farSingleSophieFourBinaryIndexList farElevenIndexList 206599997 19878
      (fun s => 2 * s - 1789) = 964 := by decide +kernel
  unfold farTwoBinaryOneElevenPairs farThreeBinaryOneElevenPairs
  exact ⟨(far_four_supported_count 20284 (fun s => 2 * s - s / 2 - 1800)).trans hTwo,
    (far_four_supported_count 19878 (fun s => 2 * s - 1789)).trans hThree⟩

#print axioms far_single_sophie_four_binary_index_list_eq
#print axioms far_single_sophie_four_binary_index_count
#print axioms far_single_sophie_four_binary_pair_counts

end OMA.Erdos1052Z11FarFourBinaryIndexCatalogs
