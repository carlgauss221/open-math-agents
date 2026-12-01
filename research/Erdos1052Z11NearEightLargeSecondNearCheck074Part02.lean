import Erdos1052Z11NearEightLargeSecondNearCheck074Part00
import Erdos1052Z11NearEightLargeSecondNearCheck074Part01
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

theorem nearEightLargeSecondNearBlock128Head1SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock128Head1SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock128Head1SplitS3SplitT1
    (nearEightLargeSecondNearBlock128Head1SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock128Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock128Head1SplitS3Split)

theorem nearEightLargeSecondNearBlock128Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 ([314422407899058274303,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 342821937246779184127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock128Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock128Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock128Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock128Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock128Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock128Head1SplitS5
    (nearEightLargeSecondNearBlock128Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock128Head1 :
    ((squareSecondNearHeads128.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads128.drop 1).take 1 = [(314422407899058274303, 342821937246779184127, 487300670404803166207)])
    nearEightLargeSecondNearBlock128Head1Split

theorem nearEightLargeSecondNearBlock128Tail :
    (squareSecondNearHeads128.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock128 :
    squareSecondNearHeads128.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock128Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock128Head1
    (nearEightLargeSecondNearBlock128Tail))

theorem nearEightLargeSecondNearBlock129Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock129Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock129Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock129Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock129Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock129Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock129Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
