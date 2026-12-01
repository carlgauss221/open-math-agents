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

theorem nearEightLargeFirstNearBlock262Head4SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head4SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head4SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head4SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock262Head4SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock262Head4SplitS1SplitT1
    (nearEightLargeFirstNearBlock262Head4SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock262Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock262Head4SplitS1Split)

theorem nearEightLargeFirstNearBlock262Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 527497616439822516223 ([487300670404803166207,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (487300670404803166207, 498650091216252698623, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock262Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock262Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock262Head4SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock262Head4SplitS3
    (nearEightLargeFirstNearBlock262Head4SplitTail))))

theorem nearEightLargeFirstNearBlock262Head4 :
    ((squareFirstNearHeads262.drop 22).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads262.drop 22).take 1 = [(487300670404803166207, 498650091216252698623, 527497616439822516223)])
    nearEightLargeFirstNearBlock262Head4Split

theorem nearEightLargeFirstNearBlock262Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 574669824898593973831 ([487300670404803166207,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 574669824898593973831 ([487300670404803166207,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock262Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 574669824898593973831 ([487300670404803166207,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 487300670404803166207 498650091216252698623 574669824898593973831 ([487300670404803166207,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
