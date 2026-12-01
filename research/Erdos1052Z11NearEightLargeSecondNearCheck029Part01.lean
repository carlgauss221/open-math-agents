import Erdos1052Z11NearEightLargeSecondNearCheck029Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck028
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

theorem nearEightLargeSecondNearBlock51Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1545350439897193424527 ([177917354031751407391,383634630657928331263,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1545350439897193424527 ([177917354031751407391,383634630657928331263,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock51Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1545350439897193424527 ([177917354031751407391,383634630657928331263,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1545350439897193424527 ([177917354031751407391,383634630657928331263,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock51Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1545350439897193424527 ([177917354031751407391,383634630657928331263,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1545350439897193424527 ([177917354031751407391,383634630657928331263,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock51Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock51Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock51Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock51Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock51Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock51Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock51Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock51Head0SplitS6
    (nearEightLargeSecondNearBlock51Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock51Head0 :
    ((squareSecondNearHeads51.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads51.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 1545350439897193424527)])
    nearEightLargeSecondNearBlock51Head0Split

theorem nearEightLargeSecondNearBlock51Tail :
    (squareSecondNearHeads51.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock51 :
    squareSecondNearHeads51.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock51Head0
    (nearEightLargeSecondNearBlock51Tail)

theorem nearEightLargeSecondNearBlock52Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock52Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock52Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
