import Erdos1052Z11FarFourBinaryIndexCatalogs

namespace OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (farBinaryHalfIndices7571 farElevenHalfIndices15112)
open OMA.Erdos1052Z11FarFourBinaryIndexCatalogs
  (farSingleSophieFourBinaryIndices farSingleSophieFourBinaryIndexList
    far_single_sophie_four_binary_index_list_eq)
open OMA.Erdos1052Z11SupportIndexLists
  (farElevenIndexList far_eleven_index_list_eq far_eleven_index_list_nodup)
open OMA.Erdos1052Z11SupportIndexPairCounting (countPairRows)
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs (farFiveLargeHalfIndexPairs)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
  (restrictHalfIndexPairs farTwoBinaryOneElevenPairs farThreeBinaryOneElevenPairs)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def farSingleSophieTwoBinaryIndices : Finset ℕ :=
  farBinaryHalfIndices7571.filter (fun s => s ≤ 2591)

def farSingleSophieTwoBinaryIndexList : List ℕ := [2557, 2591]

theorem far_single_sophie_two_binary_index_list_eq :
    farSingleSophieTwoBinaryIndexList.toFinset = farSingleSophieTwoBinaryIndices := by
  calc
    _ = (farSingleSophieFourBinaryIndexList.filter (fun s => decide (s ≤ 2591))).toFinset := by
      decide +kernel
    _ = farSingleSophieFourBinaryIndices.filter (fun s => s ≤ 2591) := by
      simp only [List.toFinset_filter, decide_eq_true_eq, far_single_sophie_four_binary_index_list_eq]
    _ = _ := by
      ext s
      simp only [farSingleSophieFourBinaryIndices, farSingleSophieTwoBinaryIndices, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hOld, _⟩, hCut⟩
        exact ⟨hOld, hCut⟩
      · rintro ⟨hOld, hCut⟩
        exact ⟨⟨hOld, hCut.trans (by decide)⟩, hCut⟩

theorem far_single_sophie_two_binary_index_list_nodup : farSingleSophieTwoBinaryIndexList.Nodup := by
  decide +kernel

theorem far_single_sophie_two_binary_index_count : farSingleSophieTwoBinaryIndices.card = 2 :=
  (congrArg Finset.card far_single_sophie_two_binary_index_list_eq.symm).trans
    (List.toFinset_card_of_nodup far_single_sophie_two_binary_index_list_nodup)

private theorem far_two_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs farFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 2591)).card =
      countPairRows farSingleSophieTwoBinaryIndexList farElevenIndexList 206599997 cap lower :=
  filtered_supported_count_of_formula (pairs := farFiveLargeHalfIndexPairs)
    (B := farBinaryHalfIndices7571) (E := farElevenHalfIndices15112)
    (binary := farSingleSophieTwoBinaryIndexList) (eleven := farElevenIndexList)
    (cut := 2591) (offset := 206599997) (cap := cap) (lower := lower)
    rfl (far_single_sophie_two_binary_index_list_eq.trans rfl) far_eleven_index_list_eq
    far_single_sophie_two_binary_index_list_nodup far_eleven_index_list_nodup

/-- Exact pair counts for the two far support cases at the two-index cutoff. -/
theorem far_single_sophie_two_binary_pair_counts :
    (farTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 2591)).card = 482 ∧
    (farThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 2591)).card = 474 := by
  have hTwo : countPairRows farSingleSophieTwoBinaryIndexList farElevenIndexList 206599997 20284
      (fun s => 2 * s - s / 2 - 1800) = 482 := by decide +kernel
  have hThree : countPairRows farSingleSophieTwoBinaryIndexList farElevenIndexList 206599997 19878
      (fun s => 2 * s - 1789) = 474 := by decide +kernel
  unfold farTwoBinaryOneElevenPairs farThreeBinaryOneElevenPairs
  exact ⟨(far_two_supported_count 20284 (fun s => 2 * s - s / 2 - 1800)).trans hTwo,
    (far_two_supported_count 19878 (fun s => 2 * s - 1789)).trans hThree⟩

#print axioms far_single_sophie_two_binary_index_list_eq
#print axioms far_single_sophie_two_binary_index_count
#print axioms far_single_sophie_two_binary_pair_counts

end OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs
