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

theorem nearEightLargeFirstNearBlock204Head5SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 921302829984080986111 ([222800780807521697791,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 921302829984080986111 ([222800780807521697791,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head5SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 921302829984080986111 ([222800780807521697791,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 921302829984080986111 ([222800780807521697791,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 842465452428012702013, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock204Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock204Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock204Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock204Head5SplitS3
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock204Head5SplitS4
    (nearEightLargeFirstNearBlock204Head5SplitTail)))))

theorem nearEightLargeFirstNearBlock204Head5 :
    ((squareFirstNearHeads204.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads204.drop 10).take 1 = [(222800780807521697791, 842465452428012702013, 921302829984080986111)])
    nearEightLargeFirstNearBlock204Head5Split

theorem nearEightLargeFirstNearBlock204Tail :
    (squareFirstNearHeads204.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock204 :
    squareFirstNearHeads204.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock204Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock204Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock204Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock204Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock204Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock204Head5
    (nearEightLargeFirstNearBlock204Tail))))))

theorem nearEightLargeFirstNearBlock205Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 935394667426513682431 ([222800780807521697791,842465452428012702013,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 842465452428012702013, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock205Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock205Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock205Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock205Head0SplitS3
    (nearEightLargeFirstNearBlock205Head0SplitTail))))

theorem nearEightLargeFirstNearBlock205Head0 :
    ((squareFirstNearHeads205.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads205.drop 0).take 1 = [(222800780807521697791, 842465452428012702013, 935394667426513682431)])
    nearEightLargeFirstNearBlock205Head0Split

theorem nearEightLargeFirstNearBlock205Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 842465452428012702013 942757631008264484863 ([222800780807521697791,842465452428012702013,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
