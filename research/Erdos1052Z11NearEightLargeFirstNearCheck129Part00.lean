import Erdos1052Z11NearEightLargeFirstNearCheck128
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

theorem nearEightLargeFirstNearBlock201Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock201Head0SplitS1SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock201Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock201Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock201Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock201Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock201Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 842465452428012702013 ([222800780807521697791,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 574669824898593973831, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock201Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock201Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock201Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock201Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock201Head0SplitS4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock201Head0SplitS5
    (nearEightLargeFirstNearBlock201Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock201Head0 :
    ((squareFirstNearHeads201.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads201.drop 0).take 1 = [(222800780807521697791, 574669824898593973831, 842465452428012702013)])
    nearEightLargeFirstNearBlock201Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
