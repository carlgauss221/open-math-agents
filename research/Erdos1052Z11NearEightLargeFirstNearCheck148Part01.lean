import Erdos1052Z11NearEightLargeFirstNearCheck148Part00
import Erdos1052Z11NearEightLargeFirstNearCheck147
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

theorem nearEightLargeFirstNearBlock232Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 1545350439897193424527 (extendProducts ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock232Head0SplitS6SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock232Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock232Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock232Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock232Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock232Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 ([342821937246779184127,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 421232720687428272127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock232Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock232Head0SplitS9
    (nearEightLargeFirstNearBlock232Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock232Head0 :
    ((squareFirstNearHeads232.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads232.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 421232720687428272127)])
    nearEightLargeFirstNearBlock232Head0Split

theorem nearEightLargeFirstNearBlock232Tail :
    (squareFirstNearHeads232.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock232 :
    squareFirstNearHeads232.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock232Head0
    (nearEightLargeFirstNearBlock232Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
