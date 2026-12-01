import Erdos1052Z11NearEightLargeFirstNearCheck060Part00
import Erdos1052Z11NearEightLargeFirstNearCheck060Part01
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

theorem nearEightLargeFirstNearBlock96Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock96Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock96Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock96Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock96Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock96Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock96Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 942757631008264484863 ([177917354031751407391,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock96Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock96Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock96Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock96Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock96Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock96Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeFirstNearBlock96Head0SplitS6
    (nearEightLargeFirstNearBlock96Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock96Head0 :
    ((squareFirstNearHeads96.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads96.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 942757631008264484863)])
    nearEightLargeFirstNearBlock96Head0Split

theorem nearEightLargeFirstNearBlock96Tail :
    (squareFirstNearHeads96.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock96 :
    squareFirstNearHeads96.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock96Head0
    (nearEightLargeFirstNearBlock96Tail)

theorem nearEightLargeFirstNearBlock97Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock97Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 2).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock97Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 7).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock97Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock97Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock97Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock97Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock97Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock97Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock97Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock97Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
