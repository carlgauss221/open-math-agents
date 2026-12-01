import Erdos1052Z11NearEightLargeSecondNearCheck084Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck083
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

theorem nearEightLargeSecondNearBlock143Head6SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head6SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock143Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock143Head6SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock143Head6SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock143Head6SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock143Head6SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock143Head6SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock143Head6SplitS6
    (nearEightLargeSecondNearBlock143Head6SplitTail)))))))

theorem nearEightLargeSecondNearBlock143Head6 :
    ((squareSecondNearHeads143.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads143.drop 11).take 1 = [(342821937246779184127, 421232720687428272127, 487300670404803166207)])
    nearEightLargeSecondNearBlock143Head6Split

theorem nearEightLargeSecondNearBlock143Tail :
    (squareSecondNearHeads143.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143 :
    squareSecondNearHeads143.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock143Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock143Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock143Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock143Head3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock143Head4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondNearBlock143Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock143Head6
    (nearEightLargeSecondNearBlock143Tail)))))))

theorem nearEightLargeSecondNearBlock144Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock144Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 421232720687428272127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock144Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock144Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock144Head0SplitS2
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock144Head0SplitS3
    (nearEightLargeSecondNearBlock144Head0SplitTail))))

theorem nearEightLargeSecondNearBlock144Head0 :
    ((squareSecondNearHeads144.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads144.drop 0).take 1 = [(342821937246779184127, 421232720687428272127, 574669824898593973831)])
    nearEightLargeSecondNearBlock144Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
