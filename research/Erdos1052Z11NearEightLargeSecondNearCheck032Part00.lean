import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck031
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

theorem nearEightLargeSecondNearBlock56Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock56Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock56Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock56Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock56Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock56Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock56Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeSecondNearBlock56Head0SplitS6
    (nearEightLargeSecondNearBlock56Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock56Head0 :
    ((squareSecondNearHeads56.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads56.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 942757631008264484863)])
    nearEightLargeSecondNearBlock56Head0Split

theorem nearEightLargeSecondNearBlock56Tail :
    (squareSecondNearHeads56.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock56 :
    squareSecondNearHeads56.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock56Head0
    (nearEightLargeSecondNearBlock56Tail)

theorem nearEightLargeSecondNearBlock57Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
