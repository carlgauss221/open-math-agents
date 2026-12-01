import Erdos1052Z11NearEightLargeFirstNearCheck086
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

theorem nearEightLargeFirstNearBlock139Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock139Head0SplitS2SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock139Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock139Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock139Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock139Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock139Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 842465452428012702013, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock139Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock139Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock139Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock139Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock139Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock139Head0SplitS5
    (nearEightLargeFirstNearBlock139Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock139Head0 :
    ((squareFirstNearHeads139.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads139.drop 0).take 1 = [(177917354031751407391, 842465452428012702013, 942757631008264484863)])
    nearEightLargeFirstNearBlock139Head0Split

theorem nearEightLargeFirstNearBlock139Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
