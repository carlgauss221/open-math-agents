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

theorem nearEightLargeSecondNearBlock135Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 ([314422407899058274303,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 383634630657928331263, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock135Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock135Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock135Head0SplitS2
    (nearEightLargeSecondNearBlock135Head0SplitTail)))

theorem nearEightLargeSecondNearBlock135Head0 :
    ((squareSecondNearHeads135.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads135.drop 0).take 1 = [(314422407899058274303, 383634630657928331263, 921302829984080986111)])
    nearEightLargeSecondNearBlock135Head0Split

theorem nearEightLargeSecondNearBlock135Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock135Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock135Head1SplitS1
    (nearEightLargeSecondNearBlock135Head1SplitTail))

theorem nearEightLargeSecondNearBlock135Head1 :
    ((squareSecondNearHeads135.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads135.drop 1).take 1 = [(314422407899058274303, 383634630657928331263, 935394667426513682431)])
    nearEightLargeSecondNearBlock135Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
