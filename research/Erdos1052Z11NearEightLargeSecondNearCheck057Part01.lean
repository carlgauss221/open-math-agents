import Erdos1052Z11NearEightLargeSecondNearCheck057Part00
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

theorem nearEightLargeSecondNearBlock102Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS2SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 1994594657339799240703 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock102Head0SplitS2SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock102Head0SplitS2SplitT1
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock102Head0SplitS2SplitT2
    (nearEightLargeSecondNearBlock102Head0SplitS2SplitTail)))

theorem nearEightLargeSecondNearBlock102Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock102Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock102Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 2190080839788595206463 (extendProducts ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock102Head0SplitS3SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock102Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock102Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock102Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock102Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock102Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 574669824898593973831 ([222800780807521697791,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock102Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock102Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock102Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock102Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock102Head0SplitS4
    (nearEightLargeSecondNearBlock102Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock102Head0 :
    ((squareSecondNearHeads102.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads102.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 574669824898593973831)])
    nearEightLargeSecondNearBlock102Head0Split

theorem nearEightLargeSecondNearBlock102Tail :
    (squareSecondNearHeads102.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock102 :
    squareSecondNearHeads102.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock102Head0
    (nearEightLargeSecondNearBlock102Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
