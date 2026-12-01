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

theorem nearEightLargeFirstNearBlock264Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 574669824898593973831 ([498650091216252698623,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 574669824898593973831 ([498650091216252698623,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 574669824898593973831 ([498650091216252698623,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 574669824898593973831 ([498650091216252698623,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (498650091216252698623, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock264Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock264Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock264Head1SplitS2
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock264Head1SplitS3
    (nearEightLargeFirstNearBlock264Head1SplitTail))))

theorem nearEightLargeFirstNearBlock264Head1 :
    ((squareFirstNearHeads264.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads264.drop 7).take 1 = [(498650091216252698623, 527497616439822516223, 574669824898593973831)])
    nearEightLargeFirstNearBlock264Head1Split

theorem nearEightLargeFirstNearBlock264Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 527497616439822516223 648147725985517666303 ([498650091216252698623,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (498650091216252698623, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock264Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeFirstNearBlock264Head2SplitS1
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock264Head2SplitS2
    (nearEightLargeFirstNearBlock264Head2SplitTail)))

theorem nearEightLargeFirstNearBlock264Head2 :
    ((squareFirstNearHeads264.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads264.drop 8).take 1 = [(498650091216252698623, 527497616439822516223, 648147725985517666303)])
    nearEightLargeFirstNearBlock264Head2Split

theorem nearEightLargeFirstNearBlock264Head3 :
    ((squareFirstNearHeads264.drop 9).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock264Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 498650091216252698623 574669824898593973831 648147725985517666303 ([498650091216252698623,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
