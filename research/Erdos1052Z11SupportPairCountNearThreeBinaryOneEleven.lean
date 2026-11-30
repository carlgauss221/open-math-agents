import Erdos1052Z11SupportIndexPairCounting
import Erdos1052Z11SupportIndexLists

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem nearThreeBinaryOneEleven_chunk0 :
    countPairRows (nearBinaryIndexList.take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2086 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk1 :
    countPairRows ((nearBinaryIndexList.drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2415 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk2 :
    countPairRows (((nearBinaryIndexList.drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2683 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk3 :
    countPairRows ((((nearBinaryIndexList.drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2978 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk4 :
    countPairRows (((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 3112 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk5 :
    countPairRows ((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 3083 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk6 :
    countPairRows (((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 3038 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk7 :
    countPairRows ((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2987 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk8 :
    countPairRows (((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2946 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk9 :
    countPairRows ((((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2912 := by
  decide +kernel

private theorem nearThreeBinaryOneEleven_chunk10 :
    countPairRows ((((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 2511 := by
  decide +kernel

theorem nearThreeBinaryOneEleven_numeric_count :
    countPairRows nearBinaryIndexList nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) = 30751 := by
  rw [count_pair_rows_take_drop nearBinaryIndexList nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk0]
  rw [count_pair_rows_take_drop (nearBinaryIndexList.drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk1]
  rw [count_pair_rows_take_drop ((nearBinaryIndexList.drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk2]
  rw [count_pair_rows_take_drop (((nearBinaryIndexList.drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk3]
  rw [count_pair_rows_take_drop ((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk4]
  rw [count_pair_rows_take_drop (((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk5]
  rw [count_pair_rows_take_drop ((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk6]
  rw [count_pair_rows_take_drop (((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk7]
  rw [count_pair_rows_take_drop ((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk8]
  rw [count_pair_rows_take_drop (((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 20608 (fun s => 2 * s - 1859) 8,
    nearThreeBinaryOneEleven_chunk9]
  rw [nearThreeBinaryOneEleven_chunk10]

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
