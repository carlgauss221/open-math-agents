import Erdos1052Z11NearEightLargeFirstNearCheck061Part00
import Erdos1052Z11NearEightLargeFirstNearCheck061Part01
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

theorem nearEightLargeFirstNearBlock98Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 2721148123422585257983 (extendProducts ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock98Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock98Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock98Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock98Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock98Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock98Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock98Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeFirstNearBlock98Head0SplitS7
    (nearEightLargeFirstNearBlock98Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock98Head0 :
    ((squareFirstNearHeads98.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads98.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 1371287748987116736511)])
    nearEightLargeFirstNearBlock98Head0Split

theorem nearEightLargeFirstNearBlock98Tail :
    (squareFirstNearHeads98.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock98 :
    squareFirstNearHeads98.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock98Head0
    (nearEightLargeFirstNearBlock98Tail)

theorem nearEightLargeFirstNearBlock99Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
