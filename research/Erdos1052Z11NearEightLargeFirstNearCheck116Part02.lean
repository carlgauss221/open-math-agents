import Erdos1052Z11NearEightLargeFirstNearCheck116Part00
import Erdos1052Z11NearEightLargeFirstNearCheck116Part01
import Erdos1052Z11NearEightLargeFirstNearCheck115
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

theorem nearEightLargeFirstNearBlock180Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock180Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock180Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock180Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 421232720687428272127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock180Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock180Head0SplitS7
    (nearEightLargeFirstNearBlock180Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock180Head0 :
    ((squareFirstNearHeads180.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads180.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 921302829984080986111)])
    nearEightLargeFirstNearBlock180Head0Split

theorem nearEightLargeFirstNearBlock180Tail :
    (squareFirstNearHeads180.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock180 :
    squareFirstNearHeads180.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock180Head0
    (nearEightLargeFirstNearBlock180Tail)

theorem nearEightLargeFirstNearBlock181Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock181Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock181Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock181Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock181Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock181Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock181Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1197513616878056488663 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock181Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock181Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock181Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock181Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock181Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
