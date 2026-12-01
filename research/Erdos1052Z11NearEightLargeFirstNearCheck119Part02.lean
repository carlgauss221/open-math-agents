import Erdos1052Z11NearEightLargeFirstNearCheck119Part00
import Erdos1052Z11NearEightLargeFirstNearCheck119Part01
import Erdos1052Z11NearEightLargeFirstNearCheck118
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

theorem nearEightLargeFirstNearBlock186Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 1545350439897193424527 (extendProducts ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock186Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock186Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock186Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock186Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock186Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock186Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock186Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock186Head0SplitS7
    (nearEightLargeFirstNearBlock186Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock186Head0 :
    ((squareFirstNearHeads186.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads186.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 574669824898593973831)])
    nearEightLargeFirstNearBlock186Head0Split

theorem nearEightLargeFirstNearBlock186Tail :
    (squareFirstNearHeads186.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock186 :
    squareFirstNearHeads186.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock186Head0
    (nearEightLargeFirstNearBlock186Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
