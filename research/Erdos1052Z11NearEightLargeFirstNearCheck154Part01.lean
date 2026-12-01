import Erdos1052Z11NearEightLargeFirstNearCheck154Part00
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

theorem nearEightLargeFirstNearBlock241Head3SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 648147725985517666303 (extendProducts ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock241Head3SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock241Head3SplitS0SplitT1
    (nearEightLargeFirstNearBlock241Head3SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock241Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock241Head3SplitS0Split)

theorem nearEightLargeFirstNearBlock241Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 574669824898593973831 ([342821937246779184127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock241Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock241Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock241Head3SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock241Head3SplitS3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock241Head3SplitS4
    (nearEightLargeFirstNearBlock241Head3SplitTail)))))

theorem nearEightLargeFirstNearBlock241Head3 :
    ((squareFirstNearHeads241.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads241.drop 8).take 1 = [(342821937246779184127, 487300670404803166207, 574669824898593973831)])
    nearEightLargeFirstNearBlock241Head3Split

theorem nearEightLargeFirstNearBlock241Tail :
    (squareFirstNearHeads241.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock241 :
    squareFirstNearHeads241.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock241Head0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstNearBlock241Head1
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock241Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock241Head3
    (nearEightLargeFirstNearBlock241Tail))))

theorem nearEightLargeFirstNearBlock242Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
