import Erdos1052Z11NearEightLargeSecondNearCheck078Part00
import Erdos1052Z11NearEightLargeSecondNearCheck078Part01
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

theorem nearEightLargeSecondNearBlock135Head5SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock135Head5SplitS4SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock135Head5SplitS4SplitT1
    (nearEightLargeSecondNearBlock135Head5SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock135Head5SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock135Head5SplitS4Split)

theorem nearEightLargeSecondNearBlock135Head5SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock135Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock135Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock135Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock135Head5SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock135Head5SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock135Head5SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock135Head5SplitS6
    (nearEightLargeSecondNearBlock135Head5SplitTail)))))))

theorem nearEightLargeSecondNearBlock135Head5 :
    ((squareSecondNearHeads135.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads135.drop 9).take 1 = [(314422407899058274303, 421232720687428272127, 487300670404803166207)])
    nearEightLargeSecondNearBlock135Head5Split

theorem nearEightLargeSecondNearBlock135Tail :
    (squareSecondNearHeads135.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock135 :
    squareSecondNearHeads135.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock135Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock135Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock135Head2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock135Head3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock135Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock135Head5
    (nearEightLargeSecondNearBlock135Tail))))))

theorem nearEightLargeSecondNearBlock136Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
