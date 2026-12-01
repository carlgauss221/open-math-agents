import Erdos1052Z11NearEightLargeSecondNearCheck039Part00
import Erdos1052Z11NearEightLargeSecondNearCheck039Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondNearBlock70Head1SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock70Head1SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock70Head1SplitS3SplitT1
    (nearEightLargeSecondNearBlock70Head1SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock70Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock70Head1SplitS3Split)

theorem nearEightLargeSecondNearBlock70Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70Head1SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70Head1SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70Head1SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70Head1SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 2190080839788595206463 (extendProducts ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock70Head1SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock70Head1SplitS5SplitT1
    (nearEightLargeSecondNearBlock70Head1SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock70Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock70Head1SplitS5Split)

theorem nearEightLargeSecondNearBlock70Head1SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 921302829984080986111 ([177917354031751407391,527497616439822516223,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock70Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock70Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock70Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock70Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock70Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock70Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock70Head1SplitS6
    (nearEightLargeSecondNearBlock70Head1SplitTail)))))))

theorem nearEightLargeSecondNearBlock70Head1 :
    ((squareSecondNearHeads70.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads70.drop 1).take 1 = [(177917354031751407391, 527497616439822516223, 921302829984080986111)])
    nearEightLargeSecondNearBlock70Head1Split

theorem nearEightLargeSecondNearBlock70Tail :
    (squareSecondNearHeads70.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock70 :
    squareSecondNearHeads70.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock70Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock70Head1
    (nearEightLargeSecondNearBlock70Tail))

theorem nearEightLargeSecondNearBlock71Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1197513616878056488663 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1197513616878056488663 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
