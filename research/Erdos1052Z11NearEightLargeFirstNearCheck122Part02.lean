import Erdos1052Z11NearEightLargeFirstNearCheck122Part00
import Erdos1052Z11NearEightLargeFirstNearCheck122Part01
import Erdos1052Z11NearEightLargeFirstNearCheck121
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

theorem nearEightLargeFirstNearBlock190Head4SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190Head4SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190Head4SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190Head4SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 1729323243444820508671 (extendProducts ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock190Head4SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock190Head4SplitS4SplitT1
    (nearEightLargeFirstNearBlock190Head4SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock190Head4SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock190Head4SplitS4Split)

theorem nearEightLargeFirstNearBlock190Head4SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190Head4SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 ([222800780807521697791,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 498650091216252698623, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock190Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock190Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock190Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock190Head4SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock190Head4SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock190Head4SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock190Head4SplitS6
    (nearEightLargeFirstNearBlock190Head4SplitTail)))))))

theorem nearEightLargeFirstNearBlock190Head4 :
    ((squareFirstNearHeads190.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads190.drop 9).take 1 = [(222800780807521697791, 498650091216252698623, 527497616439822516223)])
    nearEightLargeFirstNearBlock190Head4Split

theorem nearEightLargeFirstNearBlock190Tail :
    (squareFirstNearHeads190.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock190 :
    squareFirstNearHeads190.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock190Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock190Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock190Head2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock190Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock190Head4
    (nearEightLargeFirstNearBlock190Tail)))))

theorem nearEightLargeFirstNearBlock191Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 921302829984080986111 (extendProducts ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 921302829984080986111 (extendProducts ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
