import Erdos1052Z11NearEightLargeSecondNearCheck053Part00
import Erdos1052Z11NearEightLargeSecondNearCheck053Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck052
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

theorem nearEightLargeSecondNearBlock95Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitS2SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 3011361496229313396223 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock95Head0SplitS2SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock95Head0SplitS2SplitT1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock95Head0SplitS2SplitT2
    (nearEightLargeSecondNearBlock95Head0SplitS2SplitTail)))

theorem nearEightLargeSecondNearBlock95Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock95Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock95Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock95Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock95Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock95Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock95Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock95Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock95Head0SplitS5
    (nearEightLargeSecondNearBlock95Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock95Head0 :
    ((squareSecondNearHeads95.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads95.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 648147725985517666303)])
    nearEightLargeSecondNearBlock95Head0Split

theorem nearEightLargeSecondNearBlock95Tail :
    (squareSecondNearHeads95.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95 :
    squareSecondNearHeads95.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock95Head0
    (nearEightLargeSecondNearBlock95Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
