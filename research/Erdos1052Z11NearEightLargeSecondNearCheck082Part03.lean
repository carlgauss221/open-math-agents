import Erdos1052Z11NearEightLargeSecondNearCheck082Part00
import Erdos1052Z11NearEightLargeSecondNearCheck082Part01
import Erdos1052Z11NearEightLargeSecondNearCheck082Part02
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

theorem nearEightLargeSecondNearBlock142Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock142Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock142Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock142Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock142Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock142Head0SplitS3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock142Head0SplitS4
    (nearEightLargeSecondNearBlock142Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock142Head0 :
    ((squareSecondNearHeads142.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads142.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 574669824898593973831)])
    nearEightLargeSecondNearBlock142Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
