import Erdos1052Z11NearEightLargeFirstNearCheck116Part00
import Erdos1052Z11NearEightLargeFirstNearCheck116Part01
import Erdos1052Z11NearEightLargeFirstNearCheck116Part02
import Erdos1052Z11NearEightLargeFirstNearCheck116Part03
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

theorem nearEightLargeFirstNearBlock181Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 421232720687428272127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock181Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock181Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock181Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock181Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock181Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock181Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock181Head0SplitS6
    (nearEightLargeFirstNearBlock181Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock181Head0 :
    ((squareFirstNearHeads181.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads181.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 935394667426513682431)])
    nearEightLargeFirstNearBlock181Head0Split

theorem nearEightLargeFirstNearBlock181Tail :
    (squareFirstNearHeads181.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock181 :
    squareFirstNearHeads181.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock181Head0
    (nearEightLargeFirstNearBlock181Tail)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
