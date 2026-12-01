import Erdos1052Z11NearEightLargeFirstNearCheck169Part00
import Erdos1052Z11NearEightLargeFirstNearCheck168
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock264Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (498650091216252698623, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock264Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock264Head4SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock264Head4SplitS2
    (nearEightLargeFirstNearBlock264Head4SplitTail)))

theorem nearEightLargeFirstNearBlock264Head4 :
    ((squareFirstNearHeads264.drop 15).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads264.drop 15).take 1 = [(498650091216252698623, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock264Head4Split

theorem nearEightLargeFirstNearBlock264Head5 :
    ((squareFirstNearHeads264.drop 16).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head6 :
    ((squareFirstNearHeads264.drop 23).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Tail :
    (squareFirstNearHeads264.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264 :
    squareFirstNearHeads264.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock264Head0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock264Head1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock264Head2
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock264Head3
    (all_of_parent_slice (i := 15) (k := 1) nearEightLargeFirstNearBlock264Head4
    (all_of_parent_slice (i := 16) (k := 7) nearEightLargeFirstNearBlock264Head5
    (all_of_parent_slice (i := 23) (k := 1) nearEightLargeFirstNearBlock264Head6
    (nearEightLargeFirstNearBlock264Tail)))))))

theorem nearEightLargeFirstNearBlock265Head0 :
    ((squareFirstNearHeads265.drop 0).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock265Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock265Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock265Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock265Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock265Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (527497616439822516223, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock265Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock265Head1SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock265Head1SplitS2
    (nearEightLargeFirstNearBlock265Head1SplitTail)))

theorem nearEightLargeFirstNearBlock265Head1 :
    ((squareFirstNearHeads265.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads265.drop 12).take 1 = [(527497616439822516223, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock265Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
