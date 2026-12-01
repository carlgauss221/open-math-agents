import Erdos1052Z11NearEightLargeSecondNearCheck028Part00
import Erdos1052Z11NearEightLargeSecondNearCheck028Part01
import Erdos1052Z11NearEightLargeSecondNearCheck028Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck027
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

theorem nearEightLargeSecondNearBlock50Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock50Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock50Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock50Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock50Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock50Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock50Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock50Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock50Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock50Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock50Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock50Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock50Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock50Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock50Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock50Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock50Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock50Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock50Head0SplitS5
    (nearEightLargeSecondNearBlock50Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock50Head0 :
    ((squareSecondNearHeads50.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads50.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 1534538522631621049663)])
    nearEightLargeSecondNearBlock50Head0Split

theorem nearEightLargeSecondNearBlock50Tail :
    (squareSecondNearHeads50.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock50 :
    squareSecondNearHeads50.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock50Head0
    (nearEightLargeSecondNearBlock50Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
