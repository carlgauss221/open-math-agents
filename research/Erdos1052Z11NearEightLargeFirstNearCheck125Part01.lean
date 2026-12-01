import Erdos1052Z11NearEightLargeFirstNearCheck125Part00
import Erdos1052Z11NearEightLargeFirstNearCheck124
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

theorem nearEightLargeFirstNearBlock194Tail :
    (squareFirstNearHeads194.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock194 :
    squareFirstNearHeads194.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock194Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock194Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock194Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock194Head3
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock194Head4
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstNearBlock194Head5
    (nearEightLargeFirstNearBlock194Tail))))))

theorem nearEightLargeFirstNearBlock195Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 842465452428012702013 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock195Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock195Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock195Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock195Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock195Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock195Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock195Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 942757631008264484863 (extendProducts ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock195Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock195Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock195Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock195Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock195Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock195Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
