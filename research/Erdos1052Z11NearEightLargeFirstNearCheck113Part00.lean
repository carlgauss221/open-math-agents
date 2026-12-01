import Erdos1052Z11NearEightLargeFirstNearCheck112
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

theorem nearEightLargeFirstNearBlock175Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock175Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock175Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock175Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock175Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock175Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock175Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 498650091216252698623 ([222800780807521697791,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 421232720687428272127, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock175Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock175Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock175Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock175Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock175Head0SplitS4
    (nearEightLargeFirstNearBlock175Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock175Head0 :
    ((squareFirstNearHeads175.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads175.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 498650091216252698623)])
    nearEightLargeFirstNearBlock175Head0Split

theorem nearEightLargeFirstNearBlock175Tail :
    (squareFirstNearHeads175.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock175 :
    squareFirstNearHeads175.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock175Head0
    (nearEightLargeFirstNearBlock175Tail)

theorem nearEightLargeFirstNearBlock176Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock176Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
