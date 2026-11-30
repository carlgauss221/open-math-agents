import Erdos1052Z11SupportIndexPairCounting
import Erdos1052Z11SupportIndexLists

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem nearTwoBinaryOneEleven_chunk0 :
    countPairRows (nearBinaryIndexList.take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 2126 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk1 :
    countPairRows ((nearBinaryIndexList.drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 2468 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk2 :
    countPairRows (((nearBinaryIndexList.drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 2759 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk3 :
    countPairRows ((((nearBinaryIndexList.drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3069 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk4 :
    countPairRows (((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3220 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk5 :
    countPairRows ((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3190 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk6 :
    countPairRows (((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3171 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk7 :
    countPairRows ((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3160 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk8 :
    countPairRows (((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3144 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk9 :
    countPairRows ((((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 3120 := by
  decide +kernel

private theorem nearTwoBinaryOneEleven_chunk10 :
    countPairRows ((((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 2723 := by
  decide +kernel

theorem nearTwoBinaryOneEleven_numeric_count :
    countPairRows nearBinaryIndexList nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) = 32150 := by
  rw [count_pair_rows_take_drop nearBinaryIndexList nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk0]
  rw [count_pair_rows_take_drop (nearBinaryIndexList.drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk1]
  rw [count_pair_rows_take_drop ((nearBinaryIndexList.drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk2]
  rw [count_pair_rows_take_drop (((nearBinaryIndexList.drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk3]
  rw [count_pair_rows_take_drop ((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk4]
  rw [count_pair_rows_take_drop (((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk5]
  rw [count_pair_rows_take_drop ((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk6]
  rw [count_pair_rows_take_drop (((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk7]
  rw [count_pair_rows_take_drop ((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk8]
  rw [count_pair_rows_take_drop (((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 21034 (fun s => 2 * s - s / 2 - 1870) 8,
    nearTwoBinaryOneEleven_chunk9]
  rw [nearTwoBinaryOneEleven_chunk10]

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
