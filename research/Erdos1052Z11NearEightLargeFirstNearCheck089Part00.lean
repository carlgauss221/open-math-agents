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

theorem nearEightLargeFirstNearBlock141Head5SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head5SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 935394667426513682431, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock141Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock141Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock141Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock141Head5SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock141Head5SplitS4
    (nearEightLargeFirstNearBlock141Head5SplitTail)))))

theorem nearEightLargeFirstNearBlock141Head5 :
    ((squareFirstNearHeads141.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads141.drop 10).take 1 = [(177917354031751407391, 935394667426513682431, 942757631008264484863)])
    nearEightLargeFirstNearBlock141Head5Split

theorem nearEightLargeFirstNearBlock141Head6SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head6SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head6SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head6SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 935394667426513682431, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock141Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock141Head6SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock141Head6SplitS2
    (nearEightLargeFirstNearBlock141Head6SplitTail)))

theorem nearEightLargeFirstNearBlock141Head6 :
    ((squareFirstNearHeads141.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads141.drop 11).take 1 = [(177917354031751407391, 935394667426513682431, 1197513616878056488663)])
    nearEightLargeFirstNearBlock141Head6Split

theorem nearEightLargeFirstNearBlock141Tail :
    (squareFirstNearHeads141.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock141 :
    squareFirstNearHeads141.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock141Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock141Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock141Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock141Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock141Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock141Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock141Head6
    (nearEightLargeFirstNearBlock141Tail)))))))

theorem nearEightLargeFirstNearBlock142Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
