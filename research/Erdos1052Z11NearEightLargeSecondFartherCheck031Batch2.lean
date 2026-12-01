import Erdos1052Z11NearEightLargeSecondFartherCheck031Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck030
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

theorem nearEightLargeSecondFartherBlock48Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 8).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock48Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock48Head0SplitS3SplitT1
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeSecondFartherBlock48Head0SplitS3SplitT2
    (nearEightLargeSecondFartherBlock48Head0SplitS3SplitTail)))

theorem nearEightLargeSecondFartherBlock48Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock48Head0SplitS3Split)

theorem nearEightLargeSecondFartherBlock48Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock48Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondFartherBlock48Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeSecondFartherBlock48Head0SplitS8
    (nearEightLargeSecondFartherBlock48Head0SplitTail)))))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
