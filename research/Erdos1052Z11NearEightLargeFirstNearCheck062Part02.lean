import Erdos1052Z11NearEightLargeFirstNearCheck062Part00
import Erdos1052Z11NearEightLargeFirstNearCheck062Part01
import Erdos1052Z11NearEightLargeFirstNearCheck061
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

theorem nearEightLargeFirstNearBlock100Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock100Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock100Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock100Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock100Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock100Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock100Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock100Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock100Head0SplitS4
    (nearEightLargeFirstNearBlock100Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock100Head0 :
    ((squareFirstNearHeads100.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads100.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 1545350439897193424527)])
    nearEightLargeFirstNearBlock100Head0Split

theorem nearEightLargeFirstNearBlock100Tail :
    (squareFirstNearHeads100.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock100 :
    squareFirstNearHeads100.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock100Head0
    (nearEightLargeFirstNearBlock100Tail)

theorem nearEightLargeFirstNearBlock101Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock101Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock101Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock101Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock101Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock101Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock101Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
