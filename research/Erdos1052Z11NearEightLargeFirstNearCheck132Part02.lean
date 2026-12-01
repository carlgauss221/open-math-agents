import Erdos1052Z11NearEightLargeFirstNearCheck132Part00
import Erdos1052Z11NearEightLargeFirstNearCheck132Part01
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

theorem nearEightLargeFirstNearBlock205Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head5SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head5SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head5SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 921302829984080986111, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock205Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock205Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock205Head5SplitS2
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock205Head5SplitS3
    (nearEightLargeFirstNearBlock205Head5SplitTail))))

theorem nearEightLargeFirstNearBlock205Head5 :
    ((squareFirstNearHeads205.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads205.drop 10).take 1 = [(222800780807521697791, 921302829984080986111, 935394667426513682431)])
    nearEightLargeFirstNearBlock205Head5Split

theorem nearEightLargeFirstNearBlock205Head6SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head6SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head6SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 921302829984080986111, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock205Head6SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock205Head6SplitS1
    (nearEightLargeFirstNearBlock205Head6SplitTail))

theorem nearEightLargeFirstNearBlock205Head6 :
    ((squareFirstNearHeads205.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads205.drop 11).take 1 = [(222800780807521697791, 921302829984080986111, 942757631008264484863)])
    nearEightLargeFirstNearBlock205Head6Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
