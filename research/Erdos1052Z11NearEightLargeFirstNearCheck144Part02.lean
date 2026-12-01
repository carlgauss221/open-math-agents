import Erdos1052Z11NearEightLargeFirstNearCheck144Part00
import Erdos1052Z11NearEightLargeFirstNearCheck144Part01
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

theorem nearEightLargeFirstNearBlock226Head3SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 487300670404803166207, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock226Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock226Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock226Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock226Head3SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock226Head3SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock226Head3SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock226Head3SplitS6
    (nearEightLargeFirstNearBlock226Head3SplitTail)))))))

theorem nearEightLargeFirstNearBlock226Head3 :
    ((squareFirstNearHeads226.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads226.drop 7).take 1 = [(314422407899058274303, 487300670404803166207, 527497616439822516223)])
    nearEightLargeFirstNearBlock226Head3Split

theorem nearEightLargeFirstNearBlock226Tail :
    (squareFirstNearHeads226.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock226 :
    squareFirstNearHeads226.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock226Head0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeFirstNearBlock226Head1
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock226Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock226Head3
    (nearEightLargeFirstNearBlock226Tail))))

theorem nearEightLargeFirstNearBlock227Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock227Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock227Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock227Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock227Head0SplitS2
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock227Head0SplitS3
    (nearEightLargeFirstNearBlock227Head0SplitTail))))

theorem nearEightLargeFirstNearBlock227Head0 :
    ((squareFirstNearHeads227.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads227.drop 0).take 1 = [(314422407899058274303, 487300670404803166207, 574669824898593973831)])
    nearEightLargeFirstNearBlock227Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
