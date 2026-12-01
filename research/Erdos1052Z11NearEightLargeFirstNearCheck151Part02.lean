import Erdos1052Z11NearEightLargeFirstNearCheck151Part00
import Erdos1052Z11NearEightLargeFirstNearCheck151Part01
import Erdos1052Z11NearEightLargeFirstNearCheck150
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

theorem nearEightLargeFirstNearBlock237Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock237Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock237Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock237Head2SplitS2
    (nearEightLargeFirstNearBlock237Head2SplitTail)))

theorem nearEightLargeFirstNearBlock237Head2 :
    ((squareFirstNearHeads237.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads237.drop 2).take 1 = [(342821937246779184127, 383634630657928331263, 935394667426513682431)])
    nearEightLargeFirstNearBlock237Head2Split

theorem nearEightLargeFirstNearBlock237Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock237Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock237Head3SplitS1
    (nearEightLargeFirstNearBlock237Head3SplitTail))

theorem nearEightLargeFirstNearBlock237Head3 :
    ((squareFirstNearHeads237.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads237.drop 3).take 1 = [(342821937246779184127, 383634630657928331263, 942757631008264484863)])
    nearEightLargeFirstNearBlock237Head3Split

theorem nearEightLargeFirstNearBlock237Head4 :
    ((squareFirstNearHeads237.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head5 :
    ((squareFirstNearHeads237.drop 5).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Tail :
    (squareFirstNearHeads237.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237 :
    squareFirstNearHeads237.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock237Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock237Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock237Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock237Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock237Head4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock237Head5
    (nearEightLargeFirstNearBlock237Tail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
