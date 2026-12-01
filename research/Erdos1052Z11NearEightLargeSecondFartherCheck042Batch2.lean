import Erdos1052Z11NearEightLargeSecondFartherCheck042Batch1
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

theorem nearEightLargeSecondFartherBlock64Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock64Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock64Head2SplitS1
    (nearEightLargeSecondFartherBlock64Head2SplitTail))

theorem nearEightLargeSecondFartherBlock64Head2 :
    ((squareSecondFartherHeads64.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads64.drop 2).take 1 = [(117845041088275939327, 177917354031751407391, 383634630657928331263)])
    nearEightLargeSecondFartherBlock64Head2Split

theorem nearEightLargeSecondFartherBlock64Head3 :
    ((squareSecondFartherHeads64.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64Tail :
    (squareSecondFartherHeads64.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock64 :
    squareSecondFartherHeads64.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock64Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock64Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock64Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock64Head3
    (nearEightLargeSecondFartherBlock64Tail))))

theorem nearEightLargeSecondFartherBlock65Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 4).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 314422407899058274303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock65Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 9) nearEightLargeSecondFartherBlock65Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock65Head0SplitS0SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
