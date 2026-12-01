import Erdos1052Z11NearEightLargeFirstNearCheck077Part00
import Erdos1052Z11NearEightLargeFirstNearCheck077Part01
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

theorem nearEightLargeFirstNearBlock123Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock123Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock123Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock123Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock123Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 527497616439822516223, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock123Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock123Head0SplitS8
    (nearEightLargeFirstNearBlock123Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock123Head0 :
    ((squareFirstNearHeads123.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads123.drop 0).take 1 = [(177917354031751407391, 527497616439822516223, 942757631008264484863)])
    nearEightLargeFirstNearBlock123Head0Split

theorem nearEightLargeFirstNearBlock123Tail :
    (squareFirstNearHeads123.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock123 :
    squareFirstNearHeads123.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock123Head0
    (nearEightLargeFirstNearBlock123Tail)

theorem nearEightLargeFirstNearBlock124Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock124Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 1545350439897193424527 (extendProducts ([177917354031751407391,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
