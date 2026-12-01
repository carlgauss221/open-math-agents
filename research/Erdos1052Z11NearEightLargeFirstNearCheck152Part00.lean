import Erdos1052Z11NearEightLargeFirstNearCheck151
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

theorem nearEightLargeFirstNearBlock238Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock238Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock238Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock238Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock238Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock238Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock238Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 487300670404803166207 ([342821937246779184127,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock238Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock238Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstNearBlock238Head0SplitS8
    (nearEightLargeFirstNearBlock238Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock238Head0 :
    ((squareFirstNearHeads238.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads238.drop 0).take 1 = [(342821937246779184127, 421232720687428272127, 487300670404803166207)])
    nearEightLargeFirstNearBlock238Head0Split

theorem nearEightLargeFirstNearBlock238Tail :
    (squareFirstNearHeads238.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock238 :
    squareFirstNearHeads238.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock238Head0
    (nearEightLargeFirstNearBlock238Tail)

theorem nearEightLargeFirstNearBlock239Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock239Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock239Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock239Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock239Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock239Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 421232720687428272127 498650091216252698623 ([342821937246779184127,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock239Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
