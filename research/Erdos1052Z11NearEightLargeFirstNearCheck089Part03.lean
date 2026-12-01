import Erdos1052Z11NearEightLargeFirstNearCheck089Part00
import Erdos1052Z11NearEightLargeFirstNearCheck089Part01
import Erdos1052Z11NearEightLargeFirstNearCheck089Part02
import Erdos1052Z11NearEightLargeFirstNearCheck088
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

theorem nearEightLargeFirstNearBlock142Head6SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head6SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head6SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 942757631008264484863, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock142Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock142Head6SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock142Head6SplitS2
    (nearEightLargeFirstNearBlock142Head6SplitTail)))

theorem nearEightLargeFirstNearBlock142Head6 :
    ((squareFirstNearHeads142.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads142.drop 10).take 1 = [(177917354031751407391, 942757631008264484863, 1371287748987116736511)])
    nearEightLargeFirstNearBlock142Head6Split

theorem nearEightLargeFirstNearBlock142Head7SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1534538522631621049663 ([177917354031751407391,942757631008264484863,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1534538522631621049663 ([177917354031751407391,942757631008264484863,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head7SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1534538522631621049663 ([177917354031751407391,942757631008264484863,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1534538522631621049663 ([177917354031751407391,942757631008264484863,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head7SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1534538522631621049663 ([177917354031751407391,942757631008264484863,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 942757631008264484863 1534538522631621049663 ([177917354031751407391,942757631008264484863,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head7Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 942757631008264484863, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock142Head7SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock142Head7SplitS1
    (nearEightLargeFirstNearBlock142Head7SplitTail))

theorem nearEightLargeFirstNearBlock142Head7 :
    ((squareFirstNearHeads142.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads142.drop 11).take 1 = [(177917354031751407391, 942757631008264484863, 1534538522631621049663)])
    nearEightLargeFirstNearBlock142Head7Split

theorem nearEightLargeFirstNearBlock142Head8 :
    ((squareFirstNearHeads142.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head9 :
    ((squareFirstNearHeads142.drop 13).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
