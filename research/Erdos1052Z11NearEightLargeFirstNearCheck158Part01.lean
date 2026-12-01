import Erdos1052Z11NearEightLargeFirstNearCheck158Part00
import Erdos1052Z11NearEightLargeFirstNearCheck157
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

theorem nearEightLargeFirstNearBlock247Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 942757631008264484863 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock247Head0SplitS5SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock247Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock247Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock247Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock247Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock247Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 421232720687428272127, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock247Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock247Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock247Head0SplitS8
    (nearEightLargeFirstNearBlock247Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock247Head0 :
    ((squareFirstNearHeads247.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads247.drop 0).take 1 = [(383634630657928331263, 421232720687428272127, 527497616439822516223)])
    nearEightLargeFirstNearBlock247Head0Split

theorem nearEightLargeFirstNearBlock247Tail :
    (squareFirstNearHeads247.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247 :
    squareFirstNearHeads247.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock247Head0
    (nearEightLargeFirstNearBlock247Tail)

theorem nearEightLargeFirstNearBlock248Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
