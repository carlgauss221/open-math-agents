import Erdos1052Z11NearEightLargeFirstFartherCheck087Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck086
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

theorem nearEightLargeFirstFartherBlock133Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 314422407899058274303 ([177917354031751407391,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 314422407899058274303 ([177917354031751407391,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 314422407899058274303 ([177917354031751407391,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 314422407899058274303 ([177917354031751407391,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 314422407899058274303 ([177917354031751407391,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 314422407899058274303 ([177917354031751407391,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (177917354031751407391, 202913604079687311403, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock133Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock133Head2SplitS1
    (nearEightLargeFirstFartherBlock133Head2SplitTail))

theorem nearEightLargeFirstFartherBlock133Head2 :
    ((squareFirstFartherHeads133.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads133.drop 10).take 1 = [(177917354031751407391, 202913604079687311403, 314422407899058274303)])
    nearEightLargeFirstFartherBlock133Head2Split

theorem nearEightLargeFirstFartherBlock133Head3 :
    ((squareFirstFartherHeads133.drop 11).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 222800780807521697791 314422407899058274303 ([177917354031751407391,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 222800780807521697791 314422407899058274303 ([177917354031751407391,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 222800780807521697791 314422407899058274303 ([177917354031751407391,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 222800780807521697791 314422407899058274303 ([177917354031751407391,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head4SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 222800780807521697791 314422407899058274303 ([177917354031751407391,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 222800780807521697791 314422407899058274303 ([177917354031751407391,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (177917354031751407391, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock133Head4SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock133Head4SplitS1
    (nearEightLargeFirstFartherBlock133Head4SplitTail))

theorem nearEightLargeFirstFartherBlock133Head4 :
    ((squareFirstFartherHeads133.drop 18).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads133.drop 18).take 1 = [(177917354031751407391, 222800780807521697791, 314422407899058274303)])
    nearEightLargeFirstFartherBlock133Head4Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
