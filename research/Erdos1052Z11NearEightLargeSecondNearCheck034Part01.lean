import Erdos1052Z11NearEightLargeSecondNearCheck034Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck033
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

theorem nearEightLargeSecondNearBlock60Head2 :
    ((squareSecondNearHeads60.drop 2).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head3 :
    ((squareSecondNearHeads60.drop 4).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Tail :
    (squareSecondNearHeads60.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60 :
    squareSecondNearHeads60.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock60Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock60Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock60Head2
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock60Head3
    (nearEightLargeSecondNearBlock60Tail))))

theorem nearEightLargeSecondNearBlock61Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 87762156118087246450687)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 87762156118087246450687)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock61Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 87762156118087246450687)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 87762156118087246450687)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock61Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 87762156118087246450687) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock61Head0SplitS0SplitT0
    (nearEightLargeSecondNearBlock61Head0SplitS0SplitTail)

theorem nearEightLargeSecondNearBlock61Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [87762156118087246450687])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock61Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock61Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 96363567882850084585471 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 96363567882850084585471 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock61Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 96363567882850084585471 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 96363567882850084585471 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 96363567882850084585471)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
