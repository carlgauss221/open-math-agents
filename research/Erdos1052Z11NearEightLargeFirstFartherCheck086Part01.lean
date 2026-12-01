import Erdos1052Z11NearEightLargeFirstFartherCheck086Part00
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

theorem nearEightLargeFirstFartherBlock131Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 202913604079687311403, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock131Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock131Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock131Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock131Head0SplitS3
    (nearEightLargeFirstFartherBlock131Head0SplitTail))))

theorem nearEightLargeFirstFartherBlock131Head0 :
    ((squareFirstFartherHeads131.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads131.drop 0).take 1 = [(117845041088275939327, 202913604079687311403, 314422407899058274303)])
    nearEightLargeFirstFartherBlock131Head0Split

theorem nearEightLargeFirstFartherBlock131Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 342821937246779184127 ([117845041088275939327,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 342821937246779184127 ([117845041088275939327,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 342821937246779184127 ([117845041088275939327,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 342821937246779184127 ([117845041088275939327,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 342821937246779184127 ([117845041088275939327,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 342821937246779184127 ([117845041088275939327,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 202913604079687311403, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock131Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstFartherBlock131Head1SplitS1
    (nearEightLargeFirstFartherBlock131Head1SplitTail))

theorem nearEightLargeFirstFartherBlock131Head1 :
    ((squareFirstFartherHeads131.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads131.drop 1).take 1 = [(117845041088275939327, 202913604079687311403, 342821937246779184127)])
    nearEightLargeFirstFartherBlock131Head1Split

theorem nearEightLargeFirstFartherBlock131Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 383634630657928331263 ([117845041088275939327,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 383634630657928331263 ([117845041088275939327,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 383634630657928331263 ([117845041088275939327,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 383634630657928331263 ([117845041088275939327,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 383634630657928331263 ([117845041088275939327,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 202913604079687311403 383634630657928331263 ([117845041088275939327,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock131Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 202913604079687311403, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock131Head2SplitS0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock131Head2SplitS1
    (nearEightLargeFirstFartherBlock131Head2SplitTail))

theorem nearEightLargeFirstFartherBlock131Head2 :
    ((squareFirstFartherHeads131.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads131.drop 2).take 1 = [(117845041088275939327, 202913604079687311403, 383634630657928331263)])
    nearEightLargeFirstFartherBlock131Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
