import Erdos1052Z11NearEightLargeFirstNearCheck113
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

theorem nearEightLargeFirstNearBlock176Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock176Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 13).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock176Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock176Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 421232720687428272127, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock176Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock176Head0SplitS7
    (all_of_parent_slice (i := 13) (k := 2) nearEightLargeFirstNearBlock176Head0SplitS8
    (nearEightLargeFirstNearBlock176Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock176Head0 :
    ((squareFirstNearHeads176.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads176.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 527497616439822516223)])
    nearEightLargeFirstNearBlock176Head0Split

theorem nearEightLargeFirstNearBlock176Tail :
    (squareFirstNearHeads176.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock176 :
    squareFirstNearHeads176.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock176Head0
    (nearEightLargeFirstNearBlock176Tail)

theorem nearEightLargeFirstNearBlock177Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock177Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock177Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock177Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock177Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock177Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock177Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock177Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock177Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock177Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock177Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
