import Erdos1052Z11NearEightLargeFirstFartherCheck081Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck080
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

theorem nearEightLargeFirstFartherBlock123Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock123Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock123Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock123Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock123Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock123Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock123Head0SplitS5
    (nearEightLargeFirstFartherBlock123Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock123Head0 :
    ((squareFirstFartherHeads123.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads123.drop 0).take 1 = [(111400390403704158943, 202913604079687311403, 222800780807521697791)])
    nearEightLargeFirstFartherBlock123Head0Split

theorem nearEightLargeFirstFartherBlock123Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 314422407899058274303 ([111400390403704158943,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 202913604079687311403, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock123Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock123Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstFartherBlock123Head1SplitS2
    (nearEightLargeFirstFartherBlock123Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock123Head1 :
    ((squareFirstFartherHeads123.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads123.drop 1).take 1 = [(111400390403704158943, 202913604079687311403, 314422407899058274303)])
    nearEightLargeFirstFartherBlock123Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
