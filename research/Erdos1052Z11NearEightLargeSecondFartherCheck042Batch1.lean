import Erdos1052Z11NearEightLargeSecondFartherCheck042Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck041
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

theorem nearEightLargeSecondFartherBlock64Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 177917354031751407391, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock64Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock64Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock64Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock64Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock64Head0SplitS4
    (nearEightLargeSecondFartherBlock64Head0SplitTail)))))

theorem nearEightLargeSecondFartherBlock64Head0 :
    ((squareSecondFartherHeads64.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads64.drop 0).take 1 = [(117845041088275939327, 177917354031751407391, 314422407899058274303)])
    nearEightLargeSecondFartherBlock64Head0Split

theorem nearEightLargeSecondFartherBlock64Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock64Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock64Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock64Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock64Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock64Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock64Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock64Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondFartherBlock64Head1SplitS1
    (nearEightLargeSecondFartherBlock64Head1SplitTail))

theorem nearEightLargeSecondFartherBlock64Head1 :
    ((squareSecondFartherHeads64.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads64.drop 1).take 1 = [(117845041088275939327, 177917354031751407391, 342821937246779184127)])
    nearEightLargeSecondFartherBlock64Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
