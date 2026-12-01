import Erdos1052Z11NearEightLargeSecondNearCheck019Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck018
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

theorem nearEightLargeSecondNearBlock34Head0SplitS3SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 3).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS3SplitT4 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 4).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS3SplitT5 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 5).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 45546842632128360292351 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 45546842632128360292351) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS3SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS3SplitT1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS3SplitT2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS3SplitT3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS3SplitT4
    (all_of_parent_slice (i := 5) (k := 9) nearEightLargeSecondNearBlock34Head0SplitS3SplitT5
    (nearEightLargeSecondNearBlock34Head0SplitS3SplitTail))))))

theorem nearEightLargeSecondNearBlock34Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [45546842632128360292351])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock34Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock34Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 314422407899058274303, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock34Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock34Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock34Head0SplitS6
    (nearEightLargeSecondNearBlock34Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock34Head0 :
    ((squareSecondNearHeads34.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads34.drop 0).take 1 = [(177917354031751407391, 314422407899058274303, 1684930904856882839551)])
    nearEightLargeSecondNearBlock34Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
