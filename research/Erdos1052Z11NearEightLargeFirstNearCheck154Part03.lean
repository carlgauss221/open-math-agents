import Erdos1052Z11NearEightLargeFirstNearCheck154Part00
import Erdos1052Z11NearEightLargeFirstNearCheck154Part01
import Erdos1052Z11NearEightLargeFirstNearCheck154Part02
import Erdos1052Z11NearEightLargeFirstNearCheck153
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

theorem nearEightLargeFirstNearBlock242Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 842465452428012702013 ([342821937246779184127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 842465452428012702013 ([342821937246779184127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 842465452428012702013 ([342821937246779184127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 842465452428012702013 ([342821937246779184127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 842465452428012702013 ([342821937246779184127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 842465452428012702013 ([342821937246779184127,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 487300670404803166207, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock242Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock242Head1SplitS1
    (nearEightLargeFirstNearBlock242Head1SplitTail))

theorem nearEightLargeFirstNearBlock242Head1 :
    ((squareFirstNearHeads242.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads242.drop 1).take 1 = [(342821937246779184127, 487300670404803166207, 842465452428012702013)])
    nearEightLargeFirstNearBlock242Head1Split

theorem nearEightLargeFirstNearBlock242Head2 :
    ((squareFirstNearHeads242.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head3 :
    ((squareFirstNearHeads242.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head4SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
