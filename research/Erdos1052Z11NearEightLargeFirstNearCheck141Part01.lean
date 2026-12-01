import Erdos1052Z11NearEightLargeFirstNearCheck141Part00
import Erdos1052Z11NearEightLargeFirstNearCheck140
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

theorem nearEightLargeFirstNearBlock221Head4 :
    ((squareFirstNearHeads221.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Head5 :
    ((squareFirstNearHeads221.drop 5).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221Tail :
    (squareFirstNearHeads221.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock221 :
    squareFirstNearHeads221.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock221Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock221Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock221Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock221Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock221Head4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock221Head5
    (nearEightLargeFirstNearBlock221Tail))))))

theorem nearEightLargeFirstNearBlock222Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock222Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock222Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock222Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock222Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock222Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock222Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
