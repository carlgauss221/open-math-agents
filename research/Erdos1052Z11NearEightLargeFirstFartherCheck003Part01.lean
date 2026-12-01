import Erdos1052Z11NearEightLargeFirstFartherCheck003Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck002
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

theorem nearEightLargeFirstFartherBlock6Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 3011361496229313396223 (extendProducts ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock6Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock6Head0SplitS2SplitT1
    (nearEightLargeFirstFartherBlock6Head0SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock6Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock6Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock6Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 314422407899058274303 ([62331255119565671263,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock6Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock6Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock6Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock6Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock6Head0SplitS4
    (nearEightLargeFirstFartherBlock6Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock6Head0 :
    ((squareFirstFartherHeads6.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads6.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 314422407899058274303)])
    nearEightLargeFirstFartherBlock6Head0Split

theorem nearEightLargeFirstFartherBlock6Tail :
    (squareFirstFartherHeads6.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock6 :
    squareFirstFartherHeads6.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock6Head0
    (nearEightLargeFirstFartherBlock6Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
