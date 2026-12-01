import Erdos1052Z11NearEightLargeFirstNearCheck154Part00
import Erdos1052Z11NearEightLargeFirstNearCheck154Part01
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

theorem nearEightLargeFirstNearBlock242Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 842465452428012702013 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock242Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock242Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock242Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock242Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock242Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock242Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock242Head0SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock242Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock242Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock242Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock242Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock242Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 487300670404803166207 648147725985517666303 ([342821937246779184127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock242Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock242Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock242Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock242Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock242Head0SplitS4
    (nearEightLargeFirstNearBlock242Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock242Head0 :
    ((squareFirstNearHeads242.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads242.drop 0).take 1 = [(342821937246779184127, 487300670404803166207, 648147725985517666303)])
    nearEightLargeFirstNearBlock242Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
