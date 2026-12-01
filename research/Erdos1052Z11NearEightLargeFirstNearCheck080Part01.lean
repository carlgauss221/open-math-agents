import Erdos1052Z11NearEightLargeFirstNearCheck080Part00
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

theorem nearEightLargeFirstNearBlock129Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head0SplitS6SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 12).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock129Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeFirstNearBlock129Head0SplitS6SplitT1
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS6SplitT2
    (nearEightLargeFirstNearBlock129Head0SplitS6SplitTail)))

theorem nearEightLargeFirstNearBlock129Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock129Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock129Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock129Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 574669824898593973831, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock129Head0SplitS5
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock129Head0SplitS6
    (nearEightLargeFirstNearBlock129Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock129Head0 :
    ((squareFirstNearHeads129.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads129.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 942757631008264484863)])
    nearEightLargeFirstNearBlock129Head0Split

theorem nearEightLargeFirstNearBlock129Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 1197513616878056488663 ([177917354031751407391,574669824898593973831,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
