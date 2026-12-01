import Erdos1052Z11NearEightLargeFirstNearCheck086Part00
import Erdos1052Z11NearEightLargeFirstNearCheck086Part01
import Erdos1052Z11NearEightLargeFirstNearCheck086Part02
import Erdos1052Z11NearEightLargeFirstNearCheck085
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

theorem nearEightLargeFirstNearBlock138Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head1SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 935394667426513682431 ([177917354031751407391,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 842465452428012702013, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock138Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock138Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock138Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock138Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock138Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock138Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock138Head1SplitS6
    (nearEightLargeFirstNearBlock138Head1SplitTail)))))))

theorem nearEightLargeFirstNearBlock138Head1 :
    ((squareFirstNearHeads138.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads138.drop 1).take 1 = [(177917354031751407391, 842465452428012702013, 935394667426513682431)])
    nearEightLargeFirstNearBlock138Head1Split

theorem nearEightLargeFirstNearBlock138Tail :
    (squareFirstNearHeads138.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138 :
    squareFirstNearHeads138.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock138Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock138Head1
    (nearEightLargeFirstNearBlock138Tail))

theorem nearEightLargeFirstNearBlock139Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1197513616878056488663 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock139Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock139Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock139Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock139Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock139Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock139Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
