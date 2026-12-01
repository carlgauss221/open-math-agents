import Erdos1052Z11NearEightLargeSecondNearCheck074Part00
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

theorem nearEightLargeSecondNearBlock128Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 342821937246779184127, 421232720687428272127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock128Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock128Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock128Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock128Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock128Head0SplitS4
    (nearEightLargeSecondNearBlock128Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock128Head0 :
    ((squareSecondNearHeads128.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads128.drop 0).take 1 = [(314422407899058274303, 342821937246779184127, 421232720687428272127)])
    nearEightLargeSecondNearBlock128Head0Split

theorem nearEightLargeSecondNearBlock128Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 942757631008264484863 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock128Head1SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock128Head1SplitS2SplitT1
    (nearEightLargeSecondNearBlock128Head1SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock128Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock128Head1SplitS2Split)

theorem nearEightLargeSecondNearBlock128Head1SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
