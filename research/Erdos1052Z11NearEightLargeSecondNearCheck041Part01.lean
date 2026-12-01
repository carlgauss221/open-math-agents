import Erdos1052Z11NearEightLargeSecondNearCheck041Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck040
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

theorem nearEightLargeSecondNearBlock73Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock73Head2SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock73Head2SplitS0SplitT1
    (nearEightLargeSecondNearBlock73Head2SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock73Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock73Head2SplitS0Split)

theorem nearEightLargeSecondNearBlock73Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1684930904856882839551 ([177917354031751407391,527497616439822516223,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock73Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock73Head2SplitS1
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock73Head2SplitS2
    (nearEightLargeSecondNearBlock73Head2SplitTail)))

theorem nearEightLargeSecondNearBlock73Head2 :
    ((squareSecondNearHeads73.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads73.drop 2).take 1 = [(177917354031751407391, 527497616439822516223, 1684930904856882839551)])
    nearEightLargeSecondNearBlock73Head2Split

theorem nearEightLargeSecondNearBlock73Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1729323243444820508671 ([177917354031751407391,527497616439822516223,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 527497616439822516223, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock73Head3SplitS0
    (nearEightLargeSecondNearBlock73Head3SplitTail)

theorem nearEightLargeSecondNearBlock73Head3 :
    ((squareSecondNearHeads73.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads73.drop 3).take 1 = [(177917354031751407391, 527497616439822516223, 1729323243444820508671)])
    nearEightLargeSecondNearBlock73Head3Split

theorem nearEightLargeSecondNearBlock73Head4 :
    ((squareSecondNearHeads73.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73Tail :
    (squareSecondNearHeads73.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock73 :
    squareSecondNearHeads73.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock73Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock73Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock73Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock73Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock73Head4
    (nearEightLargeSecondNearBlock73Tail)))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
