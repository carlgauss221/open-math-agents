import Erdos1052Z11NearEightLargeFirstNearCheck144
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

theorem nearEightLargeFirstNearBlock227Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 842465452428012702013 ([314422407899058274303,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 842465452428012702013 ([314422407899058274303,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 842465452428012702013 ([314422407899058274303,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 842465452428012702013 ([314422407899058274303,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 842465452428012702013 ([314422407899058274303,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 842465452428012702013 ([314422407899058274303,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 487300670404803166207, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock227Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeFirstNearBlock227Head2SplitS1
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock227Head2SplitS2
    (nearEightLargeFirstNearBlock227Head2SplitTail)))

theorem nearEightLargeFirstNearBlock227Head2 :
    ((squareFirstNearHeads227.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads227.drop 2).take 1 = [(314422407899058274303, 487300670404803166207, 842465452428012702013)])
    nearEightLargeFirstNearBlock227Head2Split

theorem nearEightLargeFirstNearBlock227Head3 :
    ((squareFirstNearHeads227.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head4 :
    ((squareFirstNearHeads227.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Tail :
    (squareFirstNearHeads227.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227 :
    squareFirstNearHeads227.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock227Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock227Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock227Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock227Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock227Head4
    (nearEightLargeFirstNearBlock227Tail)))))

theorem nearEightLargeFirstNearBlock228Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 ([314422407899058274303,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 ([314422407899058274303,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
