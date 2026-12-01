import Erdos1052Z11NearEightLargeFirstNearCheck147Part00
import Erdos1052Z11NearEightLargeFirstNearCheck147Part01
import Erdos1052Z11NearEightLargeFirstNearCheck147Part02
import Erdos1052Z11NearEightLargeFirstNearCheck146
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

theorem nearEightLargeFirstNearBlock231Head0 :
    ((squareFirstNearHeads231.drop 0).take 15).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock231Head1 :
    ((squareFirstNearHeads231.drop 15).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock231Tail :
    (squareFirstNearHeads231.drop 22).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock231 :
    squareFirstNearHeads231.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 15) nearEightLargeFirstNearBlock231Head0
    (all_of_parent_slice (i := 15) (k := 7) nearEightLargeFirstNearBlock231Head1
    (nearEightLargeFirstNearBlock231Tail))

theorem nearEightLargeFirstNearBlock232Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 842465452428012702013 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock232Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock232Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock232Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock232Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock232Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock232Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock232Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock232Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock232Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock232Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock232Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
