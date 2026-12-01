import Erdos1052Z11NearEightLargeSecondNearCheck030Part00
import Erdos1052Z11NearEightLargeSecondNearCheck030Part01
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

theorem nearEightLargeSecondNearBlock53Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock53Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock53Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock53Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock53Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock53Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock53Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock53Head1SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondNearBlock53Head1SplitS1SplitT1
    (nearEightLargeSecondNearBlock53Head1SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock53Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock53Head1SplitS1Split)

theorem nearEightLargeSecondNearBlock53Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 ([177917354031751407391,383634630657928331263,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock53Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock53Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock53Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock53Head1SplitS3
    (nearEightLargeSecondNearBlock53Head1SplitTail))))

theorem nearEightLargeSecondNearBlock53Head1 :
    ((squareSecondNearHeads53.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads53.drop 1).take 1 = [(177917354031751407391, 383634630657928331263, 1994594657339799240703)])
    nearEightLargeSecondNearBlock53Head1Split

theorem nearEightLargeSecondNearBlock53Tail :
    (squareSecondNearHeads53.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock53 :
    squareSecondNearHeads53.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock53Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock53Head1
    (nearEightLargeSecondNearBlock53Tail))

theorem nearEightLargeSecondNearBlock54Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
