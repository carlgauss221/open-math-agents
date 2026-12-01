import Erdos1052Z11NearEightLargeFirstNearCheck089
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

theorem nearEightLargeFirstNearBlock142Head10SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head10SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head10Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 1197513616878056488663, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock142Head10SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock142Head10SplitS1
    (nearEightLargeFirstNearBlock142Head10SplitTail))

theorem nearEightLargeFirstNearBlock142Head10 :
    ((squareFirstNearHeads142.drop 19).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads142.drop 19).take 1 = [(177917354031751407391, 1197513616878056488663, 1371287748987116736511)])
    nearEightLargeFirstNearBlock142Head10Split

theorem nearEightLargeFirstNearBlock142Head11 :
    ((squareFirstNearHeads142.drop 20).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Head12 :
    ((squareFirstNearHeads142.drop 21).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142Tail :
    (squareFirstNearHeads142.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock142 :
    squareFirstNearHeads142.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock142Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock142Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock142Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock142Head3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock142Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock142Head5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock142Head6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock142Head7
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock142Head8
    (all_of_parent_slice (i := 13) (k := 6) nearEightLargeFirstNearBlock142Head9
    (all_of_parent_slice (i := 19) (k := 1) nearEightLargeFirstNearBlock142Head10
    (all_of_parent_slice (i := 20) (k := 1) nearEightLargeFirstNearBlock142Head11
    (all_of_parent_slice (i := 21) (k := 3) nearEightLargeFirstNearBlock142Head12
    (nearEightLargeFirstNearBlock142Tail)))))))))))))

theorem nearEightLargeFirstNearBlock143Head0 :
    ((squareFirstNearHeads143.drop 0).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock143Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 1534538522631621049663 ([177917354031751407391,1371287748987116736511,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 1534538522631621049663 ([177917354031751407391,1371287748987116736511,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock143Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 1534538522631621049663 ([177917354031751407391,1371287748987116736511,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 1534538522631621049663 ([177917354031751407391,1371287748987116736511,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock143Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 1534538522631621049663 ([177917354031751407391,1371287748987116736511,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 1371287748987116736511 1534538522631621049663 ([177917354031751407391,1371287748987116736511,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock143Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 1371287748987116736511, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock143Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock143Head1SplitS1
    (nearEightLargeFirstNearBlock143Head1SplitTail))

theorem nearEightLargeFirstNearBlock143Head1 :
    ((squareFirstNearHeads143.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads143.drop 4).take 1 = [(177917354031751407391, 1371287748987116736511, 1534538522631621049663)])
    nearEightLargeFirstNearBlock143Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
