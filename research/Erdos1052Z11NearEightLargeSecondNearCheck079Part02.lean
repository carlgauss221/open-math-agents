import Erdos1052Z11NearEightLargeSecondNearCheck079Part00
import Erdos1052Z11NearEightLargeSecondNearCheck079Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck078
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

theorem nearEightLargeSecondNearBlock136Head2SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 ([314422407899058274303,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 ([314422407899058274303,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head2SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 ([314422407899058274303,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 ([314422407899058274303,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 ([314422407899058274303,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 ([314422407899058274303,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 421232720687428272127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock136Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock136Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock136Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock136Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock136Head2SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock136Head2SplitS5
    (nearEightLargeSecondNearBlock136Head2SplitTail))))))

theorem nearEightLargeSecondNearBlock136Head2 :
    ((squareSecondNearHeads136.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads136.drop 2).take 1 = [(314422407899058274303, 421232720687428272127, 648147725985517666303)])
    nearEightLargeSecondNearBlock136Head2Split

theorem nearEightLargeSecondNearBlock136Tail :
    (squareSecondNearHeads136.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136 :
    squareSecondNearHeads136.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock136Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock136Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock136Head2
    (nearEightLargeSecondNearBlock136Tail)))

theorem nearEightLargeSecondNearBlock137Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 891203123142730227457 ([314422407899058274303,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 891203123142730227457 ([314422407899058274303,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 891203123142730227457 ([314422407899058274303,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 891203123142730227457 ([314422407899058274303,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 891203123142730227457 ([314422407899058274303,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 891203123142730227457 ([314422407899058274303,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 421232720687428272127, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock137Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock137Head0SplitS1
    (nearEightLargeSecondNearBlock137Head0SplitTail))

theorem nearEightLargeSecondNearBlock137Head0 :
    ((squareSecondNearHeads137.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads137.drop 0).take 1 = [(314422407899058274303, 421232720687428272127, 891203123142730227457)])
    nearEightLargeSecondNearBlock137Head0Split

theorem nearEightLargeSecondNearBlock137Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 921302829984080986111 ([314422407899058274303,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 921302829984080986111 ([314422407899058274303,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
