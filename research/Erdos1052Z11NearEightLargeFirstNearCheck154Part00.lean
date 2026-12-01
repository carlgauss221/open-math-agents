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

theorem nearEightLargeFirstNearBlock241Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 498650091216252698623 ([342821937246779184127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock241Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock241Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock241Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock241Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock241Head2SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock241Head2SplitS5
    (nearEightLargeFirstNearBlock241Head2SplitTail))))))

theorem nearEightLargeFirstNearBlock241Head2 :
    ((squareFirstNearHeads241.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads241.drop 7).take 1 = [(342821937246779184127, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstNearBlock241Head2Split

theorem nearEightLargeFirstNearBlock241Head3SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
