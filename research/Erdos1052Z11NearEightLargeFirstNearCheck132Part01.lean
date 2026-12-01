import Erdos1052Z11NearEightLargeFirstNearCheck132Part00
import Erdos1052Z11NearEightLargeFirstNearCheck131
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

theorem nearEightLargeFirstNearBlock205Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 842465452428012702013, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock205Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeFirstNearBlock205Head1SplitS1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock205Head1SplitS2
    (nearEightLargeFirstNearBlock205Head1SplitTail)))

theorem nearEightLargeFirstNearBlock205Head1 :
    ((squareFirstNearHeads205.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads205.drop 1).take 1 = [(222800780807521697791, 842465452428012702013, 942757631008264484863)])
    nearEightLargeFirstNearBlock205Head1Split

theorem nearEightLargeFirstNearBlock205Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 1197513616878056488663 ([222800780807521697791,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 1197513616878056488663 ([222800780807521697791,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 1197513616878056488663 ([222800780807521697791,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 1197513616878056488663 ([222800780807521697791,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 1197513616878056488663 ([222800780807521697791,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 1197513616878056488663 ([222800780807521697791,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 842465452428012702013, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock205Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock205Head2SplitS1
    (nearEightLargeFirstNearBlock205Head2SplitTail))

theorem nearEightLargeFirstNearBlock205Head2 :
    ((squareFirstNearHeads205.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads205.drop 2).take 1 = [(222800780807521697791, 842465452428012702013, 1197513616878056488663)])
    nearEightLargeFirstNearBlock205Head2Split

theorem nearEightLargeFirstNearBlock205Head3 :
    ((squareFirstNearHeads205.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head4 :
    ((squareFirstNearHeads205.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
