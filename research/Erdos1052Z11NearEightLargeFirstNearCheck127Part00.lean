import Erdos1052Z11NearEightLargeFirstNearCheck126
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

theorem nearEightLargeFirstNearBlock197Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock197Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock197Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock197Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock197Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock197Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock197Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 842465452428012702013 ([222800780807521697791,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 527497616439822516223, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock197Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock197Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock197Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock197Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock197Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock197Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock197Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeFirstNearBlock197Head0SplitS7
    (nearEightLargeFirstNearBlock197Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock197Head0 :
    ((squareFirstNearHeads197.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads197.drop 0).take 1 = [(222800780807521697791, 527497616439822516223, 842465452428012702013)])
    nearEightLargeFirstNearBlock197Head0Split

theorem nearEightLargeFirstNearBlock197Tail :
    (squareFirstNearHeads197.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock197 :
    squareFirstNearHeads197.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock197Head0
    (nearEightLargeFirstNearBlock197Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
