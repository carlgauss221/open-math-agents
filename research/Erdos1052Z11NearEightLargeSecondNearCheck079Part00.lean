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

theorem nearEightLargeSecondNearBlock136Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 421232720687428272127, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock136Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock136Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock136Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock136Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock136Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock136Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondNearBlock136Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondNearBlock136Head0SplitS7
    (nearEightLargeSecondNearBlock136Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock136Head0 :
    ((squareSecondNearHeads136.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads136.drop 0).take 1 = [(314422407899058274303, 421232720687428272127, 527497616439822516223)])
    nearEightLargeSecondNearBlock136Head0Split

theorem nearEightLargeSecondNearBlock136Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 574669824898593973831 ([314422407899058274303,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock136Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 421232720687428272127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock136Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock136Head1SplitS1
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock136Head1SplitS2
    (nearEightLargeSecondNearBlock136Head1SplitTail)))

theorem nearEightLargeSecondNearBlock136Head1 :
    ((squareSecondNearHeads136.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads136.drop 1).take 1 = [(314422407899058274303, 421232720687428272127, 574669824898593973831)])
    nearEightLargeSecondNearBlock136Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
