import Erdos1052Z11SupportIndexPairCounting
import Erdos1052Z11SupportIndexLists

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem farThreeBinaryOneEleven_chunk0 :
    countPairRows (farBinaryIndexList.take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2056 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk1 :
    countPairRows ((farBinaryIndexList.drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2388 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk2 :
    countPairRows (((farBinaryIndexList.drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2659 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk3 :
    countPairRows ((((farBinaryIndexList.drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2917 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk4 :
    countPairRows (((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2982 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk5 :
    countPairRows ((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2954 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk6 :
    countPairRows (((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2907 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk7 :
    countPairRows ((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2856 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk8 :
    countPairRows (((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2814 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk9 :
    countPairRows ((((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 2782 := by
  decide +kernel

private theorem farThreeBinaryOneEleven_chunk10 :
    countPairRows ((((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 688 := by
  decide +kernel

theorem farThreeBinaryOneEleven_numeric_count :
    countPairRows farBinaryIndexList farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) = 28003 := by
  rw [count_pair_rows_take_drop farBinaryIndexList farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk0]
  rw [count_pair_rows_take_drop (farBinaryIndexList.drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk1]
  rw [count_pair_rows_take_drop ((farBinaryIndexList.drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk2]
  rw [count_pair_rows_take_drop (((farBinaryIndexList.drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk3]
  rw [count_pair_rows_take_drop ((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk4]
  rw [count_pair_rows_take_drop (((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk5]
  rw [count_pair_rows_take_drop ((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk6]
  rw [count_pair_rows_take_drop (((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk7]
  rw [count_pair_rows_take_drop ((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk8]
  rw [count_pair_rows_take_drop (((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 19878 (fun s => 2 * s - 1789) 8,
    farThreeBinaryOneEleven_chunk9]
  rw [farThreeBinaryOneEleven_chunk10]

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
