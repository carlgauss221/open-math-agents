import Erdos1052Z11NearEightLargeSecondNearCheck085Part00
import Erdos1052Z11NearEightLargeSecondNearCheck085Part01
import Erdos1052Z11NearEightLargeSecondNearCheck085Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck084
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

theorem nearEightLargeSecondNearBlock145Head5SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head5SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head5SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock145Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock145Head5SplitS1
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock145Head5SplitS2
    (nearEightLargeSecondNearBlock145Head5SplitTail)))

theorem nearEightLargeSecondNearBlock145Head5 :
    ((squareSecondNearHeads145.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads145.drop 10).take 1 = [(342821937246779184127, 574669824898593973831, 648147725985517666303)])
    nearEightLargeSecondNearBlock145Head5Split

theorem nearEightLargeSecondNearBlock145Head6 :
    ((squareSecondNearHeads145.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head7 :
    ((squareSecondNearHeads145.drop 12).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head8 :
    ((squareSecondNearHeads145.drop 18).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock145Head9SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 648147725985517666303 891203123142730227457 ([342821937246779184127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
