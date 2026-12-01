import Erdos1052Z11NearEightLargeFirstNearCheck136Part00
import Erdos1052Z11NearEightLargeFirstNearCheck136Part01
import Erdos1052Z11NearEightLargeFirstNearCheck136Part02
import Erdos1052Z11NearEightLargeFirstNearCheck135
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

theorem nearEightLargeFirstNearBlock214Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 942757631008264484863 ([314422407899058274303,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 942757631008264484863 ([314422407899058274303,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock214Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 942757631008264484863 ([314422407899058274303,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 942757631008264484863 ([314422407899058274303,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock214Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 942757631008264484863 ([314422407899058274303,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 942757631008264484863 ([314422407899058274303,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock214Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 342821937246779184127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock214Head3SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock214Head3SplitS1
    (nearEightLargeFirstNearBlock214Head3SplitTail))

theorem nearEightLargeFirstNearBlock214Head3 :
    ((squareFirstNearHeads214.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads214.drop 3).take 1 = [(314422407899058274303, 342821937246779184127, 942757631008264484863)])
    nearEightLargeFirstNearBlock214Head3Split

theorem nearEightLargeFirstNearBlock214Head4 :
    ((squareFirstNearHeads214.drop 4).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock214Head5 :
    ((squareFirstNearHeads214.drop 6).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock214Tail :
    (squareFirstNearHeads214.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock214 :
    squareFirstNearHeads214.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock214Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock214Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock214Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock214Head3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock214Head4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock214Head5
    (nearEightLargeFirstNearBlock214Tail))))))

theorem nearEightLargeFirstNearBlock215Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock215Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock215Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock215Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock215Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock215Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock215Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock215Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock215Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
