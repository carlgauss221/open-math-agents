import Erdos1052Z11SingleSophieBinaryPairBridge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineBinaryIndexCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (nearBinaryHalfIndices7851 nearElevenHalfIndices15669)
open OMA.Erdos1052Z11SupportIndexLists
  (nearBinaryIndexList near_binary_index_list_eq nearElevenIndexList
    near_eleven_index_list_eq near_eleven_index_list_nodup)
open OMA.Erdos1052Z11SupportIndexPairCounting (countPairRows)
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs (nearFiveLargeHalfIndexPairs)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
  (restrictHalfIndexPairs nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs)
open private trimmed_count_from_first_eight from Erdos1052Z11SingleSophieBinaryPairNumerics
open private nearTwoBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearTwoBinaryOneEleven
open private nearThreeBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearThreeBinaryOneEleven

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def nearSingleSophieNineBinaryIndices : Finset ℕ :=
  nearBinaryHalfIndices7851.filter (fun s => s ≤ 3083)

def nearSingleSophieNineBinaryIndexList : List ℕ :=
  [2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083]

theorem near_single_sophie_nine_binary_index_list_eq :
    nearSingleSophieNineBinaryIndexList.toFinset = nearSingleSophieNineBinaryIndices := by
  calc
    _ = (nearBinaryIndexList.filter (fun s => decide (s ≤ 3083))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      near_binary_index_list_eq, nearSingleSophieNineBinaryIndices]

theorem near_single_sophie_nine_binary_index_list_nodup : nearSingleSophieNineBinaryIndexList.Nodup := by
  decide +kernel

theorem near_single_sophie_nine_binary_index_count : nearSingleSophieNineBinaryIndices.card = 9 :=
  (congrArg Finset.card near_single_sophie_nine_binary_index_list_eq.symm).trans
    (List.toFinset_card_of_nodup near_single_sophie_nine_binary_index_list_nodup)

private theorem near_nine_supported_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 ≤ 3083)).card =
      countPairRows nearSingleSophieNineBinaryIndexList nearElevenIndexList 213949997 cap lower :=
  filtered_supported_count_of_formula (pairs := nearFiveLargeHalfIndexPairs)
    (B := nearBinaryHalfIndices7851) (E := nearElevenHalfIndices15669)
    (binary := nearSingleSophieNineBinaryIndexList) (eleven := nearElevenIndexList)
    (cut := 3083) (offset := 213949997) (cap := cap) (lower := lower)
    rfl (near_single_sophie_nine_binary_index_list_eq.trans rfl) near_eleven_index_list_eq
    near_single_sophie_nine_binary_index_list_nodup near_eleven_index_list_nodup

/-- Exact pair counts for the two close support cases at the nine-index cutoff. -/
theorem near_single_sophie_nine_binary_pair_counts :
    (nearTwoBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3083)).card = 2417 ∧
    (nearThreeBinaryOneElevenPairs.filter (fun st => st.1 ≤ 3083)).card = 2369 := by
  have hPrefix : nearSingleSophieNineBinaryIndexList.take 8 = nearBinaryIndexList.take 8 := by
    decide +kernel
  have hTwoTail : countPairRows (nearSingleSophieNineBinaryIndexList.drop 8)
      nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 291 := by
    decide +kernel
  have hThreeTail : countPairRows (nearSingleSophieNineBinaryIndexList.drop 8)
      nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 283 := by
    decide +kernel
  unfold nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs
  exact ⟨(near_nine_supported_count 21034 (fun s => 2 * s - s / 2 - 1870)).trans
      (trimmed_count_from_first_eight hPrefix nearTwoBinaryOneEleven_chunk0 hTwoTail),
    (near_nine_supported_count 20608 (fun s => 2 * s - 1859)).trans
      (trimmed_count_from_first_eight hPrefix nearThreeBinaryOneEleven_chunk0 hThreeTail)⟩

#print axioms near_single_sophie_nine_binary_index_list_eq
#print axioms near_single_sophie_nine_binary_index_count
#print axioms near_single_sophie_nine_binary_pair_counts

end OMA.Erdos1052Z11NearNineBinaryIndexCatalogs
