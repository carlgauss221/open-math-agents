import Erdos1052Z11NearEightLargeFirstFartherCheck074Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck073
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

theorem nearEightLargeFirstFartherBlock113Head0SplitS10SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1994594657339799240703 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1994594657339799240703 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS10Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1994594657339799240703 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock113Head0SplitS10SplitT0
    (all_of_parent_slice (i := 4) (k := 9) nearEightLargeFirstFartherBlock113Head0SplitS10SplitT1
    (nearEightLargeFirstFartherBlock113Head0SplitS10SplitTail))

theorem nearEightLargeFirstFartherBlock113Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock113Head0SplitS10Split)

theorem nearEightLargeFirstFartherBlock113Head0SplitS11 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 18).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 177917354031751407391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS9
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS10
    (all_of_parent_slice (i := 11) (k := 7) nearEightLargeFirstFartherBlock113Head0SplitS11
    (nearEightLargeFirstFartherBlock113Head0SplitTail))))))))))))

theorem nearEightLargeFirstFartherBlock113Head0 :
    ((squareFirstFartherHeads113.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads113.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 177917354031751407391)])
    nearEightLargeFirstFartherBlock113Head0Split

theorem nearEightLargeFirstFartherBlock113Tail :
    (squareFirstFartherHeads113.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113 :
    squareFirstFartherHeads113.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock113Head0
    (nearEightLargeFirstFartherBlock113Tail)

theorem nearEightLargeFirstFartherBlock114Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 574669824898593973831 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock114Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock114Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock114Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock114Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock114Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock114Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock114Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstFartherBlock114Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock114Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock114Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock114Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
