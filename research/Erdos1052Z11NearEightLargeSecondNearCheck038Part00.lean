import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck037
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

theorem nearEightLargeSecondNearBlock68Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 9803234355530954362111 (extendProducts ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock68Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock68Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock68Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock68Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock68Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock68Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 574669824898593973831 ([177917354031751407391,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock68Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock68Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock68Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock68Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock68Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock68Head0SplitS5
    (nearEightLargeSecondNearBlock68Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock68Head0 :
    ((squareSecondNearHeads68.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads68.drop 0).take 1 = [(177917354031751407391, 527497616439822516223, 574669824898593973831)])
    nearEightLargeSecondNearBlock68Head0Split

theorem nearEightLargeSecondNearBlock68Tail :
    (squareSecondNearHeads68.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock68 :
    squareSecondNearHeads68.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock68Head0
    (nearEightLargeSecondNearBlock68Tail)

theorem nearEightLargeSecondNearBlock69Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 2721148123422585257983 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 2721148123422585257983 (extendProducts ([177917354031751407391,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
