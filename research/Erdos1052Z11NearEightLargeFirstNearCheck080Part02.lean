import Erdos1052Z11NearEightLargeFirstNearCheck080Part00
import Erdos1052Z11NearEightLargeFirstNearCheck080Part01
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

theorem nearEightLargeFirstNearBlock129Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 574669824898593973831, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock129Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock129Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock129Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock129Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock129Head1SplitS4
    (nearEightLargeFirstNearBlock129Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock129Head1 :
    ((squareFirstNearHeads129.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads129.drop 1).take 1 = [(177917354031751407391, 574669824898593973831, 1197513616878056488663)])
    nearEightLargeFirstNearBlock129Head1Split

theorem nearEightLargeFirstNearBlock129Tail :
    (squareFirstNearHeads129.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129 :
    squareFirstNearHeads129.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock129Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock129Head1
    (nearEightLargeFirstNearBlock129Tail))

theorem nearEightLargeFirstNearBlock130Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock130Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock130Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock130Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock130Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock130Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
