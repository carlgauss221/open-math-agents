import Erdos1052Z11NearEightLargeSecondNearCheck048Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck047
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock84Head7 :
    ((squareSecondNearHeads84.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head8 :
    ((squareSecondNearHeads84.drop 13).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head9SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head9SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head9SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 1197513616878056488663 1371287748987116736511 ([177917354031751407391,1197513616878056488663,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head9Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 1197513616878056488663, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock84Head9SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock84Head9SplitS1
    (nearEightLargeSecondNearBlock84Head9SplitTail))

theorem nearEightLargeSecondNearBlock84Head9 :
    ((squareSecondNearHeads84.drop 19).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads84.drop 19).take 1 = [(177917354031751407391, 1197513616878056488663, 1371287748987116736511)])
    nearEightLargeSecondNearBlock84Head9Split

theorem nearEightLargeSecondNearBlock84Head10 :
    ((squareSecondNearHeads84.drop 20).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head11 :
    ((squareSecondNearHeads84.drop 23).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Tail :
    (squareSecondNearHeads84.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84 :
    squareSecondNearHeads84.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock84Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock84Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock84Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock84Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock84Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock84Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock84Head6
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeSecondNearBlock84Head7
    (all_of_parent_slice (i := 13) (k := 6) nearEightLargeSecondNearBlock84Head8
    (all_of_parent_slice (i := 19) (k := 1) nearEightLargeSecondNearBlock84Head9
    (all_of_parent_slice (i := 20) (k := 3) nearEightLargeSecondNearBlock84Head10
    (all_of_parent_slice (i := 23) (k := 1) nearEightLargeSecondNearBlock84Head11
    (nearEightLargeSecondNearBlock84Tail))))))))))))

theorem nearEightLargeSecondNearBlock85Head0 :
    ((squareSecondNearHeads85.drop 0).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
