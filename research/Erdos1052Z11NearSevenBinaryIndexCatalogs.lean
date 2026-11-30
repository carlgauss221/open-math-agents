import Erdos1052Z11NearNineBinaryIndexCatalogs
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (nearBinaryHalfIndices7851 nearElevenHalfIndices15669)
open OMA.Erdos1052Z11NearNineBinaryIndexCatalogs
  (nearSingleSophieNineBinaryIndexList nearSingleSophieNineBinaryIndices
    near_single_sophie_nine_binary_index_list_eq)
open OMA.Erdos1052Z11SupportIndexLists
  (nearBinaryIndexList nearElevenIndexList near_eleven_index_list_eq near_eleven_index_list_nodup)
open OMA.Erdos1052Z11SupportIndexPairCounting (countPairRows count_pair_rows_append)
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs (nearFiveLargeHalfIndexPairs)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
  (restrictHalfIndexPairs nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs)
open private nearTwoBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearTwoBinaryOneEleven
open private nearThreeBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearThreeBinaryOneEleven

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def nearSingleSophieSevenBinaryIndices : Finset ℕ :=
  nearBinaryHalfIndices7851.filter (fun s => s ≤ 3011)

def nearSingleSophieSevenBinaryIndexList : List ℕ :=
  [2557, 2591, 2657, 2659, 2897, 2971, 3011]

theorem near_single_sophie_seven_binary_index_list_eq :
    nearSingleSophieSevenBinaryIndexList.toFinset = nearSingleSophieSevenBinaryIndices := by
  calc
    _ = (nearSingleSophieNineBinaryIndexList.filter (fun s => decide (s ≤ 3011))).toFinset := by
      decide +kernel
    _ = nearSingleSophieNineBinaryIndices.filter (fun s => s ≤ 3011) := by
      simp only [List.toFinset_filter, decide_eq_true_eq, near_single_sophie_nine_binary_index_list_eq]
    _ = _ := by
      ext s
      simp only [nearSingleSophieNineBinaryIndices, nearSingleSophieSevenBinaryIndices, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hOld, _⟩, hCut⟩
        exact ⟨hOld, hCut⟩
      · rintro ⟨hOld, hCut⟩
        exact ⟨⟨hOld, hCut.trans (by decide)⟩, hCut⟩

theorem near_single_sophie_seven_binary_index_list_nodup : nearSingleSophieSevenBinaryIndexList.Nodup := by
  decide +kernel

theorem near_single_sophie_seven_binary_index_count : nearSingleSophieSevenBinaryIndices.card = 7 :=
  (congrArg Finset.card near_single_sophie_seven_binary_index_list_eq.symm).trans
    (List.toFinset_card_of_nodup near_single_sophie_seven_binary_index_list_nodup)

private theorem near_seven_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 3011)).card =
      countPairRows nearSingleSophieSevenBinaryIndexList nearElevenIndexList 213949997 cap lower :=
  filtered_supported_count_of_formula (pairs := nearFiveLargeHalfIndexPairs)
    (B := nearBinaryHalfIndices7851) (E := nearElevenHalfIndices15669)
    (binary := nearSingleSophieSevenBinaryIndexList) (eleven := nearElevenIndexList)
    (cut := 3011) (offset := 213949997) (cap := cap) (lower := lower)
    rfl (near_single_sophie_seven_binary_index_list_eq.trans rfl) near_eleven_index_list_eq
    near_single_sophie_seven_binary_index_list_nodup near_eleven_index_list_nodup

private theorem count_seven_from_first_eight {cap total last : ℕ} {lower : ℕ → ℕ}
    (hEight : countPairRows (nearBinaryIndexList.take 8) nearElevenIndexList
      213949997 cap lower = total)
    (hLast : countPairRows [3041] nearElevenIndexList 213949997 cap lower = last) :
    countPairRows nearSingleSophieSevenBinaryIndexList nearElevenIndexList 213949997 cap lower =
      total - last := by
  have hList : nearSingleSophieSevenBinaryIndexList ++ [3041] = nearBinaryIndexList.take 8 := by
    decide +kernel
  have hTotal := (congrArg (fun bs => countPairRows bs nearElevenIndexList 213949997 cap lower)
    hList).trans hEight
  have hSum := (count_pair_rows_append nearSingleSophieSevenBinaryIndexList [3041]
    nearElevenIndexList 213949997 cap lower).symm.trans hTotal
  rw [hLast] at hSum
  omega

/-- Exact pair counts for the two close support cases after removing the last two rows. -/
theorem near_single_sophie_seven_binary_pair_counts :
    (nearTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3011)).card = 1839 ∧
    (nearThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3011)).card = 1806 := by
  have hTwoLast : countPairRows [3041] nearElevenIndexList 213949997 21034
      (fun s => 2 * s - s / 2 - 1870) = 287 := by decide +kernel
  have hThreeLast : countPairRows [3041] nearElevenIndexList 213949997 20608
      (fun s => 2 * s - 1859) = 280 := by decide +kernel
  unfold nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs
  exact ⟨(near_seven_supported_count 21034 (fun s => 2 * s - s / 2 - 1870)).trans
      (count_seven_from_first_eight nearTwoBinaryOneEleven_chunk0 hTwoLast),
    (near_seven_supported_count 20608 (fun s => 2 * s - 1859)).trans
      (count_seven_from_first_eight nearThreeBinaryOneEleven_chunk0 hThreeLast)⟩

#print axioms near_single_sophie_seven_binary_index_list_eq
#print axioms near_single_sophie_seven_binary_index_count
#print axioms near_single_sophie_seven_binary_pair_counts

end OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs
