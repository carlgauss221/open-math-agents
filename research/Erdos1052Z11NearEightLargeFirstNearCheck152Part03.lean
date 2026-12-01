import Erdos1052Z11NearEightLargeFirstNearCheck152Part00
import Erdos1052Z11NearEightLargeFirstNearCheck152Part01
import Erdos1052Z11NearEightLargeFirstNearCheck152Part02
import Erdos1052Z11NearEightLargeFirstNearCheck151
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

theorem nearEightLargeFirstNearBlock239Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 574669824898593973831 ([342821937246779184127,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 421232720687428272127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock239Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock239Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock239Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock239Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock239Head1SplitS4
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock239Head1SplitS5
    (nearEightLargeFirstNearBlock239Head1SplitTail))))))

theorem nearEightLargeFirstNearBlock239Head1 :
    ((squareFirstNearHeads239.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads239.drop 1).take 1 = [(342821937246779184127, 421232720687428272127, 574669824898593973831)])
    nearEightLargeFirstNearBlock239Head1Split

theorem nearEightLargeFirstNearBlock239Tail :
    (squareFirstNearHeads239.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239 :
    squareFirstNearHeads239.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock239Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock239Head1
    (nearEightLargeFirstNearBlock239Tail))

theorem nearEightLargeFirstNearBlock240Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock240Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock240Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeFirstNearBlock240Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock240Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock240Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 648147725985517666303 ([342821937246779184127,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock240Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
