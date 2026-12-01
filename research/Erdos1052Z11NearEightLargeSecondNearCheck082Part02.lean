import Erdos1052Z11NearEightLargeSecondNearCheck082Part00
import Erdos1052Z11NearEightLargeSecondNearCheck082Part01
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

theorem nearEightLargeSecondNearBlock141Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock141Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock141Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock141Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock141Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock141Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock141Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock141Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock141Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock141Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock141Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock141Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock141Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock141Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondNearBlock141Head0SplitS7
    (nearEightLargeSecondNearBlock141Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock141Head0 :
    ((squareSecondNearHeads141.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads141.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 487300670404803166207)])
    nearEightLargeSecondNearBlock141Head0Split

theorem nearEightLargeSecondNearBlock141Tail :
    (squareSecondNearHeads141.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock141 :
    squareSecondNearHeads141.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock141Head0
    (nearEightLargeSecondNearBlock141Tail)

theorem nearEightLargeSecondNearBlock142Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock142Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock142Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock142Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock142Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock142Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
