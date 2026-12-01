import Erdos1052Z11NearEightLargeFirstNearCheck083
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

theorem nearEightLargeFirstNearBlock134Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock134Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock134Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 648147725985517666303, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock134Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock134Head0SplitS8
    (nearEightLargeFirstNearBlock134Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock134Head0 :
    ((squareFirstNearHeads134.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads134.drop 0).take 1 = [(177917354031751407391, 648147725985517666303, 935394667426513682431)])
    nearEightLargeFirstNearBlock134Head0Split

theorem nearEightLargeFirstNearBlock134Tail :
    (squareFirstNearHeads134.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock134 :
    squareFirstNearHeads134.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock134Head0
    (nearEightLargeFirstNearBlock134Tail)

theorem nearEightLargeFirstNearBlock135Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock135Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock135Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock135Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock135Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock135Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock135Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock135Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock135Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock135Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock135Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock135Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock135Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock135Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock135Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock135Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock135Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock135Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
