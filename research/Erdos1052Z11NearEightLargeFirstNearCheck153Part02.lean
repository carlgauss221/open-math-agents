import Erdos1052Z11NearEightLargeFirstNearCheck153Part00
import Erdos1052Z11NearEightLargeFirstNearCheck153Part01
import Erdos1052Z11NearEightLargeFirstNearCheck152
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

theorem nearEightLargeFirstNearBlock240Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 842465452428012702013 ([342821937246779184127,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 842465452428012702013 ([342821937246779184127,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 842465452428012702013 ([342821937246779184127,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 842465452428012702013 ([342821937246779184127,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 842465452428012702013 ([342821937246779184127,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 842465452428012702013 ([342821937246779184127,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 421232720687428272127, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock240Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock240Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock240Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock240Head1SplitS3
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock240Head1SplitS4
    (nearEightLargeFirstNearBlock240Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock240Head1 :
    ((squareFirstNearHeads240.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads240.drop 1).take 1 = [(342821937246779184127, 421232720687428272127, 842465452428012702013)])
    nearEightLargeFirstNearBlock240Head1Split

theorem nearEightLargeFirstNearBlock240Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 921302829984080986111 ([342821937246779184127,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 421232720687428272127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock240Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock240Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock240Head2SplitS2
    (nearEightLargeFirstNearBlock240Head2SplitTail)))

theorem nearEightLargeFirstNearBlock240Head2 :
    ((squareFirstNearHeads240.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads240.drop 2).take 1 = [(342821937246779184127, 421232720687428272127, 921302829984080986111)])
    nearEightLargeFirstNearBlock240Head2Split

theorem nearEightLargeFirstNearBlock240Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 935394667426513682431 ([342821937246779184127,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 935394667426513682431 ([342821937246779184127,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
