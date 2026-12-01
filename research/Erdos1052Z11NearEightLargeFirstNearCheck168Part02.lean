import Erdos1052Z11NearEightLargeFirstNearCheck168Part00
import Erdos1052Z11NearEightLargeFirstNearCheck168Part01
import Erdos1052Z11NearEightLargeFirstNearCheck167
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

theorem nearEightLargeFirstNearBlock263Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock263Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock263Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (487300670404803166207, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock263Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock263Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock263Head2SplitS2
    (nearEightLargeFirstNearBlock263Head2SplitTail)))

theorem nearEightLargeFirstNearBlock263Head2 :
    ((squareFirstNearHeads263.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads263.drop 6).take 1 = [(487300670404803166207, 527497616439822516223, 574669824898593973831)])
    nearEightLargeFirstNearBlock263Head2Split

theorem nearEightLargeFirstNearBlock263Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock263Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock263Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock263Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (487300670404803166207, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock263Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock263Head3SplitS1
    (nearEightLargeFirstNearBlock263Head3SplitTail))

theorem nearEightLargeFirstNearBlock263Head3 :
    ((squareFirstNearHeads263.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads263.drop 7).take 1 = [(487300670404803166207, 527497616439822516223, 648147725985517666303)])
    nearEightLargeFirstNearBlock263Head3Split

theorem nearEightLargeFirstNearBlock263Head4 :
    ((squareFirstNearHeads263.drop 8).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock263Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 574669824898593973831 648147725985517666303 ([487300670404803166207,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 574669824898593973831 648147725985517666303 ([487300670404803166207,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
