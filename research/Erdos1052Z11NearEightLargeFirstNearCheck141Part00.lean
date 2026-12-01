import Erdos1052Z11NearEightLargeFirstNearCheck140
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

theorem nearEightLargeFirstNearBlock221Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 ([314422407899058274303,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock221Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock221Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock221Head2SplitS2
    (nearEightLargeFirstNearBlock221Head2SplitTail)))

theorem nearEightLargeFirstNearBlock221Head2 :
    ((squareFirstNearHeads221.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads221.drop 2).take 1 = [(314422407899058274303, 383634630657928331263, 935394667426513682431)])
    nearEightLargeFirstNearBlock221Head2Split

theorem nearEightLargeFirstNearBlock221Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 ([314422407899058274303,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 ([314422407899058274303,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 ([314422407899058274303,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 ([314422407899058274303,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 ([314422407899058274303,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 ([314422407899058274303,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock221Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock221Head3SplitS1
    (nearEightLargeFirstNearBlock221Head3SplitTail))

theorem nearEightLargeFirstNearBlock221Head3 :
    ((squareFirstNearHeads221.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads221.drop 3).take 1 = [(314422407899058274303, 383634630657928331263, 942757631008264484863)])
    nearEightLargeFirstNearBlock221Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
