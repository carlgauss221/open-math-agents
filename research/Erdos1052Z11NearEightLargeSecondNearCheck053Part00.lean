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

theorem nearEightLargeSecondNearBlock94Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock94Head2SplitS0Split)

theorem nearEightLargeSecondNearBlock94Head2SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head2SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head2SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head2SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 8439961874473915773151 (extendProducts ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock94Head2SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock94Head2SplitS1SplitT1
    (nearEightLargeSecondNearBlock94Head2SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock94Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock94Head2SplitS1Split)

theorem nearEightLargeSecondNearBlock94Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock94Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock94Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock94Head2SplitS2
    (nearEightLargeSecondNearBlock94Head2SplitTail)))

theorem nearEightLargeSecondNearBlock94Head2 :
    ((squareSecondNearHeads94.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads94.drop 7).take 1 = [(222800780807521697791, 342821937246779184127, 574669824898593973831)])
    nearEightLargeSecondNearBlock94Head2Split

theorem nearEightLargeSecondNearBlock94Tail :
    (squareSecondNearHeads94.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94 :
    squareSecondNearHeads94.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock94Head0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock94Head1
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock94Head2
    (nearEightLargeSecondNearBlock94Tail)))

theorem nearEightLargeSecondNearBlock95Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock95Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
