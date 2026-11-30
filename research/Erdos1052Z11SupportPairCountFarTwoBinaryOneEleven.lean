import Erdos1052Z11SupportIndexPairCounting
import Erdos1052Z11SupportIndexLists

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem farTwoBinaryOneEleven_chunk0 :
    countPairRows (farBinaryIndexList.take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 2101 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk1 :
    countPairRows ((farBinaryIndexList.drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 2440 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk2 :
    countPairRows (((farBinaryIndexList.drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 2737 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk3 :
    countPairRows ((((farBinaryIndexList.drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3015 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk4 :
    countPairRows (((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3107 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk5 :
    countPairRows ((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3086 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk6 :
    countPairRows (((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3064 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk7 :
    countPairRows ((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3056 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk8 :
    countPairRows (((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3037 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk9 :
    countPairRows ((((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 3015 := by
  decide +kernel

private theorem farTwoBinaryOneEleven_chunk10 :
    countPairRows ((((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 752 := by
  decide +kernel

theorem farTwoBinaryOneEleven_numeric_count :
    countPairRows farBinaryIndexList farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) = 29410 := by
  rw [count_pair_rows_take_drop farBinaryIndexList farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk0]
  rw [count_pair_rows_take_drop (farBinaryIndexList.drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk1]
  rw [count_pair_rows_take_drop ((farBinaryIndexList.drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk2]
  rw [count_pair_rows_take_drop (((farBinaryIndexList.drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk3]
  rw [count_pair_rows_take_drop ((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk4]
  rw [count_pair_rows_take_drop (((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk5]
  rw [count_pair_rows_take_drop ((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk6]
  rw [count_pair_rows_take_drop (((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk7]
  rw [count_pair_rows_take_drop ((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk8]
  rw [count_pair_rows_take_drop (((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 20284 (fun s => 2 * s - s / 2 - 1800) 8,
    farTwoBinaryOneEleven_chunk9]
  rw [farTwoBinaryOneEleven_chunk10]

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
