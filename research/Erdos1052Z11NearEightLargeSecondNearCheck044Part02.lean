import Erdos1052Z11NearEightLargeSecondNearCheck044Part00
import Erdos1052Z11NearEightLargeSecondNearCheck044Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck043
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

theorem nearEightLargeSecondNearBlock79Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock79Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock79Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock79Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock79Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock79Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock79Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 648147725985517666303, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock79Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeSecondNearBlock79Head0SplitS7
    (nearEightLargeSecondNearBlock79Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock79Head0 :
    ((squareSecondNearHeads79.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads79.drop 0).take 1 = [(177917354031751407391, 648147725985517666303, 935394667426513682431)])
    nearEightLargeSecondNearBlock79Head0Split

theorem nearEightLargeSecondNearBlock79Tail :
    (squareSecondNearHeads79.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79 :
    squareSecondNearHeads79.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock79Head0
    (nearEightLargeSecondNearBlock79Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
