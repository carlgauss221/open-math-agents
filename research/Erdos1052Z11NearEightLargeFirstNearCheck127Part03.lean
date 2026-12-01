import Erdos1052Z11NearEightLargeFirstNearCheck127Part00
import Erdos1052Z11NearEightLargeFirstNearCheck127Part01
import Erdos1052Z11NearEightLargeFirstNearCheck127Part02
import Erdos1052Z11NearEightLargeFirstNearCheck126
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

theorem nearEightLargeFirstNearBlock198Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock198Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock198Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock198Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock198Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 935394667426513682431 ([222800780807521697791,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock198Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 527497616439822516223, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock198Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock198Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock198Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock198Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock198Head1SplitS4
    (nearEightLargeFirstNearBlock198Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock198Head1 :
    ((squareFirstNearHeads198.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads198.drop 1).take 1 = [(222800780807521697791, 527497616439822516223, 935394667426513682431)])
    nearEightLargeFirstNearBlock198Head1Split

theorem nearEightLargeFirstNearBlock198Tail :
    (squareFirstNearHeads198.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock198 :
    squareFirstNearHeads198.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock198Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock198Head1
    (nearEightLargeFirstNearBlock198Tail))

theorem nearEightLargeFirstNearBlock199Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
