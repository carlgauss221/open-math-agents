import Erdos1052Z11NearEightLargeSecondFartherCheck018Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck017
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeSecondFartherBlock27Head2 :
    ((squareSecondFartherHeads27.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads27.drop 2).take 1 = [(70243201813508792023, 177917354031751407391, 891203123142730227457)])
    nearEightLargeSecondFartherBlock27Head2Split

theorem nearEightLargeSecondFartherBlock27Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 177917354031751407391, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock27Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock27Head3SplitS1
    (nearEightLargeSecondFartherBlock27Head3SplitTail))

theorem nearEightLargeSecondFartherBlock27Head3 :
    ((squareSecondFartherHeads27.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads27.drop 3).take 1 = [(70243201813508792023, 177917354031751407391, 921302829984080986111)])
    nearEightLargeSecondFartherBlock27Head3Split

theorem nearEightLargeSecondFartherBlock27Head4 :
    ((squareSecondFartherHeads27.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head5 :
    ((squareSecondFartherHeads27.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head6 :
    ((squareSecondFartherHeads27.drop 6).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Tail :
    (squareSecondFartherHeads27.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27 :
    squareSecondFartherHeads27.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock27Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock27Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock27Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock27Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock27Head4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock27Head5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock27Head6
    (nearEightLargeSecondFartherBlock27Tail)))))))

theorem nearEightLargeSecondFartherBlock28Head0 :
    ((squareSecondFartherHeads28.drop 0).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
