import Erdos1052Z11NearEightLargeFirstNearCheck143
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

theorem nearEightLargeFirstNearBlock226Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 ([314422407899058274303,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock226Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock226Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock226Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock226Head2SplitS3
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock226Head2SplitS4
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock226Head2SplitS5
    (nearEightLargeFirstNearBlock226Head2SplitTail))))))

theorem nearEightLargeFirstNearBlock226Head2 :
    ((squareFirstNearHeads226.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads226.drop 6).take 1 = [(314422407899058274303, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstNearBlock226Head2Split

theorem nearEightLargeFirstNearBlock226Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head3SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 648147725985517666303 (extendProducts ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
