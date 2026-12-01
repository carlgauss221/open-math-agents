import Erdos1052Z11NearEightLargeFirstFartherCheck085
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock130Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock130Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock130Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 222800780807521697791 ([117845041088275939327,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock130Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock130Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock130Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock130Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock130Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock130Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock130Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock130Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeFirstFartherBlock130Head0SplitS7
    (nearEightLargeFirstFartherBlock130Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock130Head0 :
    ((squareFirstFartherHeads130.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads130.drop 0).take 1 = [(117845041088275939327, 202913604079687311403, 222800780807521697791)])
    nearEightLargeFirstFartherBlock130Head0Split

theorem nearEightLargeFirstFartherBlock130Tail :
    (squareFirstFartherHeads130.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock130 :
    squareFirstFartherHeads130.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock130Head0
    (nearEightLargeFirstFartherBlock130Tail)

theorem nearEightLargeFirstFartherBlock131Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock131Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock131Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock131Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock131Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock131Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock131Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 383634630657928331263 (extendProducts ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock131Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock131Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock131Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock131Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock131Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
