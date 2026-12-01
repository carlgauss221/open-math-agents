import Erdos1052Z11NearEightLargeFirstFartherCheck013Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck012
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

theorem nearEightLargeFirstFartherBlock23Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head4SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 527497616439822516223 ([62331255119565671263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 498650091216252698623, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock23Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock23Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock23Head4SplitS2
    (nearEightLargeFirstFartherBlock23Head4SplitTail)))

theorem nearEightLargeFirstFartherBlock23Head4 :
    ((squareFirstFartherHeads23.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads23.drop 7).take 1 = [(62331255119565671263, 498650091216252698623, 527497616439822516223)])
    nearEightLargeFirstFartherBlock23Head4Split

theorem nearEightLargeFirstFartherBlock23Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 574669824898593973831 ([62331255119565671263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 574669824898593973831 ([62331255119565671263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 574669824898593973831 ([62331255119565671263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 574669824898593973831 ([62331255119565671263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head5SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 574669824898593973831 ([62331255119565671263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 498650091216252698623 574669824898593973831 ([62331255119565671263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock23Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 8) nearEightLargeFirstFartherBlock23Head5SplitS1
    (nearEightLargeFirstFartherBlock23Head5SplitTail))

theorem nearEightLargeFirstFartherBlock23Head5 :
    ((squareFirstFartherHeads23.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads23.drop 8).take 1 = [(62331255119565671263, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstFartherBlock23Head5Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
