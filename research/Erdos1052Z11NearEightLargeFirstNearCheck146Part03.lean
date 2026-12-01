import Erdos1052Z11NearEightLargeFirstNearCheck146Part00
import Erdos1052Z11NearEightLargeFirstNearCheck146Part01
import Erdos1052Z11NearEightLargeFirstNearCheck146Part02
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

theorem nearEightLargeFirstNearBlock229Head5SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head5SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 842465452428012702013 ([314422407899058274303,527497616439822516223,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 527497616439822516223, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock229Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock229Head5SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock229Head5SplitS2
    (nearEightLargeFirstNearBlock229Head5SplitTail)))

theorem nearEightLargeFirstNearBlock229Head5 :
    ((squareFirstNearHeads229.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads229.drop 9).take 1 = [(314422407899058274303, 527497616439822516223, 842465452428012702013)])
    nearEightLargeFirstNearBlock229Head5Split

theorem nearEightLargeFirstNearBlock229Head6 :
    ((squareFirstNearHeads229.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head7 :
    ((squareFirstNearHeads229.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head8 :
    ((squareFirstNearHeads229.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Tail :
    (squareFirstNearHeads229.drop 13).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229 :
    squareFirstNearHeads229.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock229Head0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeFirstNearBlock229Head1
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock229Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock229Head3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock229Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock229Head5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock229Head6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock229Head7
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock229Head8
    (nearEightLargeFirstNearBlock229Tail)))))))))

theorem nearEightLargeFirstNearBlock230Head0 :
    ((squareFirstNearHeads230.drop 0).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 574669824898593973831 648147725985517666303 ([314422407899058274303,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
