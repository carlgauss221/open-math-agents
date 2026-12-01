import Erdos1052Z11NearEightLargeFirstNearCheck127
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

theorem nearEightLargeFirstNearBlock199Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock199Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock199Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock199Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 527497616439822516223, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock199Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock199Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock199Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock199Head0SplitS3
    (nearEightLargeFirstNearBlock199Head0SplitTail))))

theorem nearEightLargeFirstNearBlock199Head0 :
    ((squareFirstNearHeads199.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads199.drop 0).take 1 = [(222800780807521697791, 527497616439822516223, 942757631008264484863)])
    nearEightLargeFirstNearBlock199Head0Split

theorem nearEightLargeFirstNearBlock199Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock199Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock199Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock199Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 527497616439822516223, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock199Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock199Head1SplitS1
    (nearEightLargeFirstNearBlock199Head1SplitTail))

theorem nearEightLargeFirstNearBlock199Head1 :
    ((squareFirstNearHeads199.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads199.drop 1).take 1 = [(222800780807521697791, 527497616439822516223, 1197513616878056488663)])
    nearEightLargeFirstNearBlock199Head1Split

theorem nearEightLargeFirstNearBlock199Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1534538522631621049663 ([222800780807521697791,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 1534538522631621049663 ([222800780807521697791,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
