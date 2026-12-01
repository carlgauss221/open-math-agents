import Erdos1052Z11NearEightLargeFirstNearCheck146Part00
import Erdos1052Z11NearEightLargeFirstNearCheck146Part01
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

theorem nearEightLargeFirstNearBlock229Head4SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head4SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head4SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock229Head4SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock229Head4SplitS1SplitT1
    (nearEightLargeFirstNearBlock229Head4SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock229Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock229Head4SplitS1Split)

theorem nearEightLargeFirstNearBlock229Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head4SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock229Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock229Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock229Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock229Head4SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock229Head4SplitS4
    (nearEightLargeFirstNearBlock229Head4SplitTail)))))

theorem nearEightLargeFirstNearBlock229Head4 :
    ((squareFirstNearHeads229.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads229.drop 8).take 1 = [(314422407899058274303, 527497616439822516223, 648147725985517666303)])
    nearEightLargeFirstNearBlock229Head4Split

theorem nearEightLargeFirstNearBlock229Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
