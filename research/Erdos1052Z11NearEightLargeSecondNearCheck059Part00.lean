import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck058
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

theorem nearEightLargeSecondNearBlock104Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock104Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock104Head0SplitS7SplitT1
    (nearEightLargeSecondNearBlock104Head0SplitS7SplitTail))

theorem nearEightLargeSecondNearBlock104Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock104Head0SplitS7Split)

theorem nearEightLargeSecondNearBlock104Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitS9 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 ([222800780807521697791,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock104Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeSecondNearBlock104Head0SplitS9
    (nearEightLargeSecondNearBlock104Head0SplitTail))))))))))

theorem nearEightLargeSecondNearBlock104Head0 :
    ((squareSecondNearHeads104.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads104.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 891203123142730227457)])
    nearEightLargeSecondNearBlock104Head0Split

theorem nearEightLargeSecondNearBlock104Tail :
    (squareSecondNearHeads104.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock104 :
    squareSecondNearHeads104.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock104Head0
    (nearEightLargeSecondNearBlock104Tail)

theorem nearEightLargeSecondNearBlock105Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
