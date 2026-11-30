import Erdos1052Z11SupportIndexPairCounting
import Erdos1052Z11SupportIndexLists

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem farTwoBinaryTwoEleven_chunk0 :
    countPairRows (farBinaryIndexList.take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 2051 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk1 :
    countPairRows ((farBinaryIndexList.drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 2383 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk2 :
    countPairRows (((farBinaryIndexList.drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 2652 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk3 :
    countPairRows ((((farBinaryIndexList.drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 2974 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk4 :
    countPairRows (((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 3207 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk5 :
    countPairRows ((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 3351 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk6 :
    countPairRows (((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 3686 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk7 :
    countPairRows ((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 3875 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk8 :
    countPairRows (((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 4110 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk9 :
    countPairRows ((((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 4345 := by
  decide +kernel

private theorem farTwoBinaryTwoEleven_chunk10 :
    countPairRows ((((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 1116 := by
  decide +kernel

theorem farTwoBinaryTwoEleven_numeric_count :
    countPairRows farBinaryIndexList farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) = 33750 := by
  rw [count_pair_rows_take_drop farBinaryIndexList farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk0]
  rw [count_pair_rows_take_drop (farBinaryIndexList.drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk1]
  rw [count_pair_rows_take_drop ((farBinaryIndexList.drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk2]
  rw [count_pair_rows_take_drop (((farBinaryIndexList.drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk3]
  rw [count_pair_rows_take_drop ((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk4]
  rw [count_pair_rows_take_drop (((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk5]
  rw [count_pair_rows_take_drop ((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk6]
  rw [count_pair_rows_take_drop (((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk7]
  rw [count_pair_rows_take_drop ((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk8]
  rw [count_pair_rows_take_drop (((((((((farBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) farElevenIndexList 206599997 30223 (fun s => 2 * s - 1639) 8,
    farTwoBinaryTwoEleven_chunk9]
  rw [farTwoBinaryTwoEleven_chunk10]

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
