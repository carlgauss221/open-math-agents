import Erdos1052Z11NearEightLargeSecondNearCheck058Part00
import Erdos1052Z11NearEightLargeSecondNearCheck058Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck057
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

theorem nearEightLargeSecondNearBlock103Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock103Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock103Head0SplitS7SplitT1
    (nearEightLargeSecondNearBlock103Head0SplitS7SplitTail))

theorem nearEightLargeSecondNearBlock103Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock103Head0SplitS7Split)

theorem nearEightLargeSecondNearBlock103Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondNearBlock103Head0SplitS8
    (nearEightLargeSecondNearBlock103Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock103Head0 :
    ((squareSecondNearHeads103.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads103.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 648147725985517666303)])
    nearEightLargeSecondNearBlock103Head0Split

theorem nearEightLargeSecondNearBlock103Tail :
    (squareSecondNearHeads103.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103 :
    squareSecondNearHeads103.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock103Head0
    (nearEightLargeSecondNearBlock103Tail)

theorem nearEightLargeSecondNearBlock104Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock104Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock104Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock104Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock104Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock104Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock104Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
