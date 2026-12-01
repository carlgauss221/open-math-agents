import Erdos1052Z11NearEightLargeFirstNearCheck142Part00
import Erdos1052Z11NearEightLargeFirstNearCheck142Part01
import Erdos1052Z11NearEightLargeFirstNearCheck141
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

theorem nearEightLargeFirstNearBlock224Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstNearBlock224Head0SplitS4SplitT0
    (nearEightLargeFirstNearBlock224Head0SplitS4SplitTail)

theorem nearEightLargeFirstNearBlock224Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock224Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock224Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock224Head0SplitS5SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock224Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock224Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock224Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock224Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock224Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 527497616439822516223 ([314422407899058274303,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock224Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 421232720687428272127, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock224Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock224Head0SplitS7
    (all_of_parent_slice (i := 10) (k := 3) nearEightLargeFirstNearBlock224Head0SplitS8
    (nearEightLargeFirstNearBlock224Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock224Head0 :
    ((squareFirstNearHeads224.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads224.drop 0).take 1 = [(314422407899058274303, 421232720687428272127, 527497616439822516223)])
    nearEightLargeFirstNearBlock224Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
