import Erdos1052Z11NearEightLargeSecondNearCheck091Part00
import Erdos1052Z11NearEightLargeSecondNearCheck091Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck090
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

theorem nearEightLargeSecondNearBlock154Head6SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head6SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head6SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head6SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock154Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeSecondNearBlock154Head6SplitS1
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock154Head6SplitS2
    (nearEightLargeSecondNearBlock154Head6SplitTail)))

theorem nearEightLargeSecondNearBlock154Head6 :
    ((squareSecondNearHeads154.drop 14).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads154.drop 14).take 1 = [(421232720687428272127, 574669824898593973831, 648147725985517666303)])
    nearEightLargeSecondNearBlock154Head6Split

theorem nearEightLargeSecondNearBlock154Head7 :
    ((squareSecondNearHeads154.drop 15).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head8 :
    ((squareSecondNearHeads154.drop 16).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head9SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 648147725985517666303 891203123142730227457 ([421232720687428272127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 648147725985517666303 891203123142730227457 ([421232720687428272127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
