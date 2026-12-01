import Erdos1052Z11NearEightLargeFirstNearCheck167Part00
import Erdos1052Z11NearEightLargeFirstNearCheck167Part01
import Erdos1052Z11NearEightLargeFirstNearCheck166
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

theorem nearEightLargeFirstNearBlock261Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 648147725985517666303 ([421232720687428272127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock261Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock261Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock261Head4SplitS2
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock261Head4SplitS3
    (nearEightLargeFirstNearBlock261Head4SplitTail))))

theorem nearEightLargeFirstNearBlock261Head4 :
    ((squareFirstNearHeads261.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads261.drop 10).take 1 = [(421232720687428272127, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock261Head4Split

theorem nearEightLargeFirstNearBlock261Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 842465452428012702013 ([421232720687428272127,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 842465452428012702013 ([421232720687428272127,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 842465452428012702013 ([421232720687428272127,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 842465452428012702013 ([421232720687428272127,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Head5SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 842465452428012702013 ([421232720687428272127,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 574669824898593973831 842465452428012702013 ([421232720687428272127,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 574669824898593973831, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock261Head5SplitS0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock261Head5SplitS1
    (nearEightLargeFirstNearBlock261Head5SplitTail))

theorem nearEightLargeFirstNearBlock261Head5 :
    ((squareFirstNearHeads261.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads261.drop 11).take 1 = [(421232720687428272127, 574669824898593973831, 842465452428012702013)])
    nearEightLargeFirstNearBlock261Head5Split

theorem nearEightLargeFirstNearBlock261Head6 :
    ((squareFirstNearHeads261.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Head7 :
    ((squareFirstNearHeads261.drop 13).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261Tail :
    (squareFirstNearHeads261.drop 20).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock261 :
    squareFirstNearHeads261.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock261Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock261Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock261Head2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock261Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock261Head4
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock261Head5
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock261Head6
    (all_of_parent_slice (i := 13) (k := 7) nearEightLargeFirstNearBlock261Head7
    (nearEightLargeFirstNearBlock261Tail))))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
