import Erdos1052Z11NearEightLargeFirstNearCheck131Part00
import Erdos1052Z11NearEightLargeFirstNearCheck130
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

theorem nearEightLargeFirstNearBlock203Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 935394667426513682431 ([222800780807521697791,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 935394667426513682431 ([222800780807521697791,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 935394667426513682431 ([222800780807521697791,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 935394667426513682431 ([222800780807521697791,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 648147725985517666303, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock203Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock203Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock203Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock203Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock203Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock203Head1SplitS5
    (nearEightLargeFirstNearBlock203Head1SplitTail))))))

theorem nearEightLargeFirstNearBlock203Head1 :
    ((squareFirstNearHeads203.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads203.drop 1).take 1 = [(222800780807521697791, 648147725985517666303, 935394667426513682431)])
    nearEightLargeFirstNearBlock203Head1Split

theorem nearEightLargeFirstNearBlock203Tail :
    (squareFirstNearHeads203.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203 :
    squareFirstNearHeads203.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock203Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock203Head1
    (nearEightLargeFirstNearBlock203Tail))

theorem nearEightLargeFirstNearBlock204Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 942757631008264484863 ([222800780807521697791,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 648147725985517666303, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock204Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock204Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock204Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock204Head0SplitS3
    (nearEightLargeFirstNearBlock204Head0SplitTail))))

theorem nearEightLargeFirstNearBlock204Head0 :
    ((squareFirstNearHeads204.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads204.drop 0).take 1 = [(222800780807521697791, 648147725985517666303, 942757631008264484863)])
    nearEightLargeFirstNearBlock204Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
