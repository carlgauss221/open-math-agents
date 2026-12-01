import Erdos1052Z11NearEightLargeSecondFartherCheck017Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck016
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

theorem nearEightLargeSecondFartherBlock27Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondFartherBlock27Head0SplitS0SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock27Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock27Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock27Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock27Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock27Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 177917354031751407391, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock27Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock27Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock27Head0SplitS2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock27Head0SplitS3
    (nearEightLargeSecondFartherBlock27Head0SplitTail))))

theorem nearEightLargeSecondFartherBlock27Head0 :
    ((squareSecondFartherHeads27.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads27.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 574669824898593973831)])
    nearEightLargeSecondFartherBlock27Head0Split

theorem nearEightLargeSecondFartherBlock27Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
