import Erdos1052Z11NearEightLargeFirstNearCheck088Part00
import Erdos1052Z11NearEightLargeFirstNearCheck087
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

theorem nearEightLargeFirstNearBlock140Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 942757631008264484863 ([177917354031751407391,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 942757631008264484863 ([177917354031751407391,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock140Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 942757631008264484863 ([177917354031751407391,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 942757631008264484863 ([177917354031751407391,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock140Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 921302829984080986111, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock140Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock140Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock140Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock140Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock140Head1SplitS4
    (nearEightLargeFirstNearBlock140Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock140Head1 :
    ((squareFirstNearHeads140.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads140.drop 1).take 1 = [(177917354031751407391, 921302829984080986111, 942757631008264484863)])
    nearEightLargeFirstNearBlock140Head1Split

theorem nearEightLargeFirstNearBlock140Tail :
    (squareFirstNearHeads140.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock140 :
    squareFirstNearHeads140.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock140Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock140Head1
    (nearEightLargeFirstNearBlock140Tail))

theorem nearEightLargeFirstNearBlock141Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 921302829984080986111, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock141Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock141Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock141Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock141Head0SplitS3
    (nearEightLargeFirstNearBlock141Head0SplitTail))))

theorem nearEightLargeFirstNearBlock141Head0 :
    ((squareFirstNearHeads141.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads141.drop 0).take 1 = [(177917354031751407391, 921302829984080986111, 1371287748987116736511)])
    nearEightLargeFirstNearBlock141Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
