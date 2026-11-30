import Erdos1052Z11SupportPairCountFarTwoBinaryOneEleven
import Erdos1052Z11SupportPairCountFarTwoBinaryTwoEleven
import Erdos1052Z11SupportPairCountFarThreeBinaryOneEleven
import Erdos1052Z11SupportPairCountNearTwoBinaryOneEleven
import Erdos1052Z11SupportPairCountNearTwoBinaryTwoEleven
import Erdos1052Z11SupportPairCountNearThreeBinaryOneEleven

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11LargeSupportIndexCatalogs
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

private theorem far_supported_count (limit : ℕ) (lower : ℕ → ℕ) :
    (restrictHalfIndexPairs farFiveLargeHalfIndexPairs limit lower).card =
      countPairRows farBinaryIndexList farElevenIndexList 206599997 limit lower :=
  restricted_pair_card_eq_count far_binary_index_list_eq far_eleven_index_list_eq
    far_binary_index_list_nodup far_eleven_index_list_nodup 206599997 limit lower

private theorem near_supported_count (limit : ℕ) (lower : ℕ → ℕ) :
    (restrictHalfIndexPairs nearFiveLargeHalfIndexPairs limit lower).card =
      countPairRows nearBinaryIndexList nearElevenIndexList 213949997 limit lower :=
  restricted_pair_card_eq_count near_binary_index_list_eq near_eleven_index_list_eq
    near_binary_index_list_nodup near_eleven_index_list_nodup 213949997 limit lower

/-- Exact sizes of the six support-specific half-index catalogs. -/
theorem large_support_index_catalog_counts :
    farTwoBinaryOneElevenPairs.card = 29410 ∧
    farTwoBinaryTwoElevenPairs.card = 33750 ∧
    farThreeBinaryOneElevenPairs.card = 28003 ∧
    nearTwoBinaryOneElevenPairs.card = 32150 ∧
    nearTwoBinaryTwoElevenPairs.card = 36863 ∧
    nearThreeBinaryOneElevenPairs.card = 30751 := by
  exact ⟨
    (far_supported_count 20284 (fun s => 2 * s - s / 2 - 1800)).trans farTwoBinaryOneEleven_numeric_count,
    (far_supported_count 30223 (fun s => 2 * s - 1639)).trans farTwoBinaryTwoEleven_numeric_count,
    (far_supported_count 19878 (fun s => 2 * s - 1789)).trans farThreeBinaryOneEleven_numeric_count,
    (near_supported_count 21034 (fun s => 2 * s - s / 2 - 1870)).trans nearTwoBinaryOneEleven_numeric_count,
    (near_supported_count 31337 (fun s => 2 * s - 1709)).trans nearTwoBinaryTwoEleven_numeric_count,
    (near_supported_count 20608 (fun s => 2 * s - 1859)).trans nearThreeBinaryOneEleven_numeric_count⟩

#print axioms large_support_index_catalog_counts

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
