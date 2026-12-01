import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck081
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

theorem nearEightLargeSecondNearBlock140Head1SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock140Head1SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock140Head1SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock140Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock140Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 421232720687428272127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock140Head1SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondNearBlock140Head1SplitS8
    (nearEightLargeSecondNearBlock140Head1SplitTail)))))))))

theorem nearEightLargeSecondNearBlock140Head1 :
    ((squareSecondNearHeads140.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads140.drop 9).take 1 = [(342821937246779184127, 383634630657928331263, 421232720687428272127)])
    nearEightLargeSecondNearBlock140Head1Split

theorem nearEightLargeSecondNearBlock140Tail :
    (squareSecondNearHeads140.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock140 :
    squareSecondNearHeads140.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondNearBlock140Head0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock140Head1
    (nearEightLargeSecondNearBlock140Tail))

theorem nearEightLargeSecondNearBlock141Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 574669824898593973831 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock141Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock141Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock141Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock141Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock141Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
