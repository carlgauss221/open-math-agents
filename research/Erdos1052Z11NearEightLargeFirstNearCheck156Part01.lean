import Erdos1052Z11NearEightLargeFirstNearCheck156Part00
import Erdos1052Z11NearEightLargeFirstNearCheck155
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

theorem nearEightLargeFirstNearBlock244Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 921302829984080986111 ([342821937246779184127,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 921302829984080986111 ([342821937246779184127,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 921302829984080986111 ([342821937246779184127,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 921302829984080986111 ([342821937246779184127,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 921302829984080986111 ([342821937246779184127,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 921302829984080986111 ([342821937246779184127,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 648147725985517666303, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock244Head2SplitS0
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock244Head2SplitS1
    (nearEightLargeFirstNearBlock244Head2SplitTail))

theorem nearEightLargeFirstNearBlock244Head2 :
    ((squareFirstNearHeads244.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads244.drop 2).take 1 = [(342821937246779184127, 648147725985517666303, 921302829984080986111)])
    nearEightLargeFirstNearBlock244Head2Split

theorem nearEightLargeFirstNearBlock244Head3 :
    ((squareFirstNearHeads244.drop 3).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head4 :
    ((squareFirstNearHeads244.drop 6).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head5 :
    ((squareFirstNearHeads244.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Tail :
    (squareFirstNearHeads244.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244 :
    squareFirstNearHeads244.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock244Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock244Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock244Head2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock244Head3
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock244Head4
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeFirstNearBlock244Head5
    (nearEightLargeFirstNearBlock244Tail))))))

theorem nearEightLargeFirstNearBlock245Head0 :
    ((squareFirstNearHeads245.drop 0).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
