import Erdos1052Z11SupportIndexPairCounting
import Erdos1052Z11SupportIndexLists

namespace OMA.Erdos1052Z11LargeSupportIndexCatalogCounts

open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem nearTwoBinaryTwoEleven_chunk0 :
    countPairRows (nearBinaryIndexList.take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 2079 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk1 :
    countPairRows ((nearBinaryIndexList.drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 2412 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk2 :
    countPairRows (((nearBinaryIndexList.drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 2674 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk3 :
    countPairRows ((((nearBinaryIndexList.drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 2990 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk4 :
    countPairRows (((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 3230 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk5 :
    countPairRows ((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 3368 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk6 :
    countPairRows (((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 3720 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk7 :
    countPairRows ((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 3898 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk8 :
    countPairRows (((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 4142 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk9 :
    countPairRows ((((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 4370 := by
  decide +kernel

private theorem nearTwoBinaryTwoEleven_chunk10 :
    countPairRows ((((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 3980 := by
  decide +kernel

theorem nearTwoBinaryTwoEleven_numeric_count :
    countPairRows nearBinaryIndexList nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) = 36863 := by
  rw [count_pair_rows_take_drop nearBinaryIndexList nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk0]
  rw [count_pair_rows_take_drop (nearBinaryIndexList.drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk1]
  rw [count_pair_rows_take_drop ((nearBinaryIndexList.drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk2]
  rw [count_pair_rows_take_drop (((nearBinaryIndexList.drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk3]
  rw [count_pair_rows_take_drop ((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk4]
  rw [count_pair_rows_take_drop (((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk5]
  rw [count_pair_rows_take_drop ((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk6]
  rw [count_pair_rows_take_drop (((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk7]
  rw [count_pair_rows_take_drop ((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk8]
  rw [count_pair_rows_take_drop (((((((((nearBinaryIndexList.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) nearElevenIndexList 213949997 31337 (fun s => 2 * s - 1709) 8,
    nearTwoBinaryTwoEleven_chunk9]
  rw [nearTwoBinaryTwoEleven_chunk10]

end OMA.Erdos1052Z11LargeSupportIndexCatalogCounts
