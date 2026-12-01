import Erdos1052Z11NearEightLargeFirstNearCheck129Part00
import Erdos1052Z11NearEightLargeFirstNearCheck129Part01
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

theorem nearEightLargeFirstNearBlock201Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head2SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head2SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head2SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head2SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock201Head2SplitS2SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock201Head2SplitS2SplitT1
    (nearEightLargeFirstNearBlock201Head2SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock201Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock201Head2SplitS2Split)

theorem nearEightLargeFirstNearBlock201Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 574669824898593973831, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock201Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock201Head2SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock201Head2SplitS2
    (nearEightLargeFirstNearBlock201Head2SplitTail)))

theorem nearEightLargeFirstNearBlock201Head2 :
    ((squareFirstNearHeads201.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads201.drop 2).take 1 = [(222800780807521697791, 574669824898593973831, 942757631008264484863)])
    nearEightLargeFirstNearBlock201Head2Split

theorem nearEightLargeFirstNearBlock201Head3 :
    ((squareFirstNearHeads201.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
