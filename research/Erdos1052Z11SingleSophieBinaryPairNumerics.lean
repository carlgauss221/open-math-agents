import Erdos1052Z11SingleSophieBinaryCatalogs
import Erdos1052Z11SupportPairCountFarTwoBinaryOneEleven
import Erdos1052Z11SupportPairCountFarThreeBinaryOneEleven
import Erdos1052Z11SupportPairCountNearTwoBinaryOneEleven
import Erdos1052Z11SupportPairCountNearThreeBinaryOneEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleSophieBinaryPairCounts

open OMA.Erdos1052Z11SingleSophieBinaryCatalogs
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
open OMA.Erdos1052Z11SupportIndexLists
open OMA.Erdos1052Z11SupportIndexPairCounting
open private farTwoBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountFarTwoBinaryOneEleven
open private farThreeBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountFarThreeBinaryOneEleven
open private nearTwoBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearTwoBinaryOneEleven
open private nearThreeBinaryOneEleven_chunk0 from Erdos1052Z11SupportPairCountNearThreeBinaryOneEleven

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem trimmed_count_from_first_eight {trimmed old eleven : List ℕ} {offset cap a b : ℕ}
    {lower : ℕ → ℕ} (hFirst : trimmed.take 8 = old.take 8)
    (hOld : countPairRows (old.take 8) eleven offset cap lower = a)
    (hTail : countPairRows (trimmed.drop 8) eleven offset cap lower = b) :
    countPairRows trimmed eleven offset cap lower = a + b :=
  (count_pair_rows_take_drop trimmed eleven offset cap lower 8).trans
    (congrArg₂ Nat.add
      ((congrArg (fun rows => countPairRows rows eleven offset cap lower) hFirst).trans hOld) hTail)

private theorem far_first_eight :
    farSingleSophieBinaryIndexList.take 8 = farBinaryIndexList.take 8 := by
  decide +kernel

private theorem near_first_eight :
    nearSingleSophieBinaryIndexList.take 8 = nearBinaryIndexList.take 8 := by
  decide +kernel

private theorem far_two_binary_tail :
    countPairRows (farSingleSophieBinaryIndexList.drop 8) farElevenIndexList 206599997 20284
      (fun s => 2 * s - s / 2 - 1800) = 1482 := by
  decide +kernel

private theorem far_three_binary_tail :
    countPairRows (farSingleSophieBinaryIndexList.drop 8) farElevenIndexList 206599997 19878
      (fun s => 2 * s - 1789) = 1446 := by
  decide +kernel

private theorem near_two_binary_tail :
    countPairRows (nearSingleSophieBinaryIndexList.drop 8) nearElevenIndexList 213949997 21034
      (fun s => 2 * s - s / 2 - 1870) = 1814 := by
  decide +kernel

private theorem near_three_binary_tail :
    countPairRows (nearSingleSophieBinaryIndexList.drop 8) nearElevenIndexList 213949997 20608
      (fun s => 2 * s - 1859) = 1772 := by
  decide +kernel

theorem far_two_binary_numeric_count :
    countPairRows farSingleSophieBinaryIndexList farElevenIndexList 206599997 20284
      (fun s => 2 * s - s / 2 - 1800) = 3583 :=
  trimmed_count_from_first_eight far_first_eight farTwoBinaryOneEleven_chunk0 far_two_binary_tail

theorem far_three_binary_numeric_count :
    countPairRows farSingleSophieBinaryIndexList farElevenIndexList 206599997 19878
      (fun s => 2 * s - 1789) = 3502 :=
  trimmed_count_from_first_eight far_first_eight farThreeBinaryOneEleven_chunk0 far_three_binary_tail

theorem near_two_binary_numeric_count :
    countPairRows nearSingleSophieBinaryIndexList nearElevenIndexList 213949997 21034
      (fun s => 2 * s - s / 2 - 1870) = 3940 :=
  trimmed_count_from_first_eight near_first_eight nearTwoBinaryOneEleven_chunk0 near_two_binary_tail

theorem near_three_binary_numeric_count :
    countPairRows nearSingleSophieBinaryIndexList nearElevenIndexList 213949997 20608
      (fun s => 2 * s - 1859) = 3858 :=
  trimmed_count_from_first_eight near_first_eight nearThreeBinaryOneEleven_chunk0 near_three_binary_tail

end OMA.Erdos1052Z11SingleSophieBinaryPairCounts
