import Erdos1052Z11NearEightLargeSecondNearCheck055Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck054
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

theorem nearEightLargeSecondNearBlock98Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock98Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock98Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock98Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock98Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock98Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock98Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock98Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock98Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock98Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock98Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock98Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock98Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock98Head0SplitS6
    (nearEightLargeSecondNearBlock98Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock98Head0 :
    ((squareSecondNearHeads98.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads98.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 942757631008264484863)])
    nearEightLargeSecondNearBlock98Head0Split

theorem nearEightLargeSecondNearBlock98Tail :
    (squareSecondNearHeads98.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98 :
    squareSecondNearHeads98.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock98Head0
    (nearEightLargeSecondNearBlock98Tail)

theorem nearEightLargeSecondNearBlock99Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock99Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 ([222800780807521697791,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
