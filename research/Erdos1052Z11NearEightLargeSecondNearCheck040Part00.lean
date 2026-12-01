import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck039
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

theorem nearEightLargeSecondNearBlock71Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock71Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock71Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock71Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock71Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock71Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock71Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 1994594657339799240703 (extendProducts ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock71Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock71Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock71Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock71Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock71Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock71Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 ([177917354031751407391,527497616439822516223,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock71Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock71Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock71Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock71Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock71Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock71Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock71Head0SplitS6
    (all_of_parent_slice (i := 10) (k := 2) nearEightLargeSecondNearBlock71Head0SplitS7
    (nearEightLargeSecondNearBlock71Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock71Head0 :
    ((squareSecondNearHeads71.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads71.drop 0).take 1 = [(177917354031751407391, 527497616439822516223, 935394667426513682431)])
    nearEightLargeSecondNearBlock71Head0Split

theorem nearEightLargeSecondNearBlock71Tail :
    (squareSecondNearHeads71.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock71 :
    squareSecondNearHeads71.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock71Head0
    (nearEightLargeSecondNearBlock71Tail)

theorem nearEightLargeSecondNearBlock72Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock72Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 ([177917354031751407391,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
