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

theorem nearEightLargeFirstNearBlock229Head0 :
    ((squareFirstNearHeads229.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head1 :
    ((squareFirstNearHeads229.drop 1).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head2 :
    ((squareFirstNearHeads229.drop 5).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head3SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head3SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head3SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock229Head3SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 648147725985517666303 (extendProducts ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock229Head3SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock229Head3SplitS0SplitT1
    (nearEightLargeFirstNearBlock229Head3SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock229Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock229Head3SplitS0Split)

theorem nearEightLargeFirstNearBlock229Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
