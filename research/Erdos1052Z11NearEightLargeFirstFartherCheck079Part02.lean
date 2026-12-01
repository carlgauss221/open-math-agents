import Erdos1052Z11NearEightLargeFirstFartherCheck079Part01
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

theorem nearEightLargeFirstFartherBlock120Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 527497616439822516223 (extendProducts ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock120Head0SplitS5SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock120Head0SplitS5SplitT1
    (nearEightLargeFirstFartherBlock120Head0SplitS5SplitTail))

theorem nearEightLargeFirstFartherBlock120Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock120Head0SplitS5Split)

theorem nearEightLargeFirstFartherBlock120Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 202913604079687311403 ([111400390403704158943,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 177917354031751407391, 202913604079687311403) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock120Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock120Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstFartherBlock120Head0SplitS8
    (nearEightLargeFirstFartherBlock120Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock120Head0 :
    ((squareFirstFartherHeads120.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads120.drop 0).take 1 = [(111400390403704158943, 177917354031751407391, 202913604079687311403)])
    nearEightLargeFirstFartherBlock120Head0Split

theorem nearEightLargeFirstFartherBlock120Tail :
    (squareFirstFartherHeads120.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock120 :
    squareFirstFartherHeads120.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock120Head0
    (nearEightLargeFirstFartherBlock120Tail)

theorem nearEightLargeFirstFartherBlock121Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
