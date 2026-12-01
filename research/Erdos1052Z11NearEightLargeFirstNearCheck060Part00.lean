import Erdos1052Z11NearEightLargeFirstNearCheck059
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock95Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock95Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock95Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock95Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock95Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock95Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock95Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock95Head0SplitS4
    (nearEightLargeFirstNearBlock95Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock95Head0 :
    ((squareFirstNearHeads95.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads95.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 935394667426513682431)])
    nearEightLargeFirstNearBlock95Head0Split

theorem nearEightLargeFirstNearBlock95Tail :
    (squareFirstNearHeads95.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock95 :
    squareFirstNearHeads95.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock95Head0
    (nearEightLargeFirstNearBlock95Tail)

theorem nearEightLargeFirstNearBlock96Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock96Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock96Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock96Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock96Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock96Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock96Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock96Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock96Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock96Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock96Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock96Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
