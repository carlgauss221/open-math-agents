import Erdos1052Z11NearEightLargeSecondNearCheck031Part00
import Erdos1052Z11NearEightLargeSecondNearCheck031Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck030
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

theorem nearEightLargeSecondNearBlock55Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock55Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock55Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock55Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock55Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock55Head0SplitS4
    (nearEightLargeSecondNearBlock55Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock55Head0 :
    ((squareSecondNearHeads55.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads55.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 935394667426513682431)])
    nearEightLargeSecondNearBlock55Head0Split

theorem nearEightLargeSecondNearBlock55Tail :
    (squareSecondNearHeads55.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55 :
    squareSecondNearHeads55.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock55Head0
    (nearEightLargeSecondNearBlock55Tail)

theorem nearEightLargeSecondNearBlock56Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock56Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock56Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock56Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock56Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock56Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock56Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
