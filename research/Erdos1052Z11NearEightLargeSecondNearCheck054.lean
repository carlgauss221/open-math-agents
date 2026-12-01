import Erdos1052Z11NearEightLargeSecondNearCheck054Part00
import Erdos1052Z11NearEightLargeSecondNearCheck054Part01
import Erdos1052Z11NearEightLargeSecondNearCheck054Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck053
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

theorem nearEightLargeSecondNearBlock97Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock97Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock97Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 935394667426513682431 ([222800780807521697791,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock97Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 342821937246779184127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock97Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock97Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock97Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock97Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock97Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock97Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock97Head0SplitS6
    (nearEightLargeSecondNearBlock97Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock97Head0 :
    ((squareSecondNearHeads97.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads97.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 935394667426513682431)])
    nearEightLargeSecondNearBlock97Head0Split

theorem nearEightLargeSecondNearBlock97Tail :
    (squareSecondNearHeads97.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock97 :
    squareSecondNearHeads97.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock97Head0
    (nearEightLargeSecondNearBlock97Tail)

theorem nearEightLargeSecondNearBlock98Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock98Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock98Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeSecondNearBlock98Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock98Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock98Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock98Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock98Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
