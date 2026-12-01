import Erdos1052Z11NearEightLargeSecondFartherCheck043Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck042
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

theorem nearEightLargeSecondFartherBlock66Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock66Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock66Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock66Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock66Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock66Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock66Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock66Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock66Head0SplitS1SplitT1
    (nearEightLargeSecondFartherBlock66Head0SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock66Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock66Head0SplitS1Split)

theorem nearEightLargeSecondFartherBlock66Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock66Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock66Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondFartherBlock66Head0SplitS2
    (nearEightLargeSecondFartherBlock66Head0SplitTail)))

theorem nearEightLargeSecondFartherBlock66Head0 :
    ((squareSecondFartherHeads66.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads66.drop 0).take 1 = [(117845041088275939327, 222800780807521697791, 314422407899058274303)])
    nearEightLargeSecondFartherBlock66Head0Split

theorem nearEightLargeSecondFartherBlock66Head1 :
    ((squareSecondFartherHeads66.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
