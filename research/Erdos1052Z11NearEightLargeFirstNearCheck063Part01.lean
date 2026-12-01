import Erdos1052Z11NearEightLargeFirstNearCheck063Part00
import Erdos1052Z11NearEightLargeFirstNearCheck062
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

theorem nearEightLargeFirstNearBlock102Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1994594657339799240703 ([177917354031751407391,421232720687428272127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1994594657339799240703 ([177917354031751407391,421232720687428272127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock102Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1994594657339799240703 ([177917354031751407391,421232720687428272127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1994594657339799240703 ([177917354031751407391,421232720687428272127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock102Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock102Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstNearBlock102Head0SplitS1
    (nearEightLargeFirstNearBlock102Head0SplitTail))

theorem nearEightLargeFirstNearBlock102Head0 :
    ((squareFirstNearHeads102.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads102.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 1994594657339799240703)])
    nearEightLargeFirstNearBlock102Head0Split

theorem nearEightLargeFirstNearBlock102Head1 :
    ((squareFirstNearHeads102.drop 1).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock102Tail :
    (squareFirstNearHeads102.drop 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock102 :
    squareFirstNearHeads102.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock102Head0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeFirstNearBlock102Head1
    (nearEightLargeFirstNearBlock102Tail))

theorem nearEightLargeFirstNearBlock103Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 87762156118087246450687 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 87762156118087246450687) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock103Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock103Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock103Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock103Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [87762156118087246450687])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock103Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock103Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 96363567882850084585471 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 96363567882850084585471 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
