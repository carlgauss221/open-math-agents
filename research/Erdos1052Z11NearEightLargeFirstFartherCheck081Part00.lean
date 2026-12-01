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

theorem nearEightLargeFirstFartherBlock122Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 383634630657928331263 ([111400390403704158943,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 383634630657928331263 ([111400390403704158943,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 383634630657928331263 ([111400390403704158943,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 383634630657928331263 ([111400390403704158943,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 383634630657928331263 ([111400390403704158943,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 383634630657928331263 ([111400390403704158943,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock122Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstFartherBlock122Head2SplitS1
    (nearEightLargeFirstFartherBlock122Head2SplitTail))

theorem nearEightLargeFirstFartherBlock122Head2 :
    ((squareFirstFartherHeads122.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads122.drop 2).take 1 = [(111400390403704158943, 177917354031751407391, 383634630657928331263)])
    nearEightLargeFirstFartherBlock122Head2Split

theorem nearEightLargeFirstFartherBlock122Head3 :
    ((squareFirstFartherHeads122.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Tail :
    (squareFirstFartherHeads122.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122 :
    squareFirstFartherHeads122.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock122Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock122Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock122Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock122Head3
    (nearEightLargeFirstFartherBlock122Tail))))

theorem nearEightLargeFirstFartherBlock123Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock123Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock123Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock123Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock123Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 202913604079687311403 222800780807521697791 ([111400390403704158943,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [314422407899058274303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock123Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
