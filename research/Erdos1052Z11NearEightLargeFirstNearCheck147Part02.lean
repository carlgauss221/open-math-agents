import Erdos1052Z11NearEightLargeFirstNearCheck147Part00
import Erdos1052Z11NearEightLargeFirstNearCheck147Part01
import Erdos1052Z11NearEightLargeFirstNearCheck146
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

theorem nearEightLargeFirstNearBlock230Head7SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 648147725985517666303 921302829984080986111 ([314422407899058274303,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 648147725985517666303 921302829984080986111 ([314422407899058274303,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head7SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 648147725985517666303 921302829984080986111 ([314422407899058274303,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 648147725985517666303 921302829984080986111 ([314422407899058274303,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head7SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 648147725985517666303 921302829984080986111 ([314422407899058274303,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 648147725985517666303 921302829984080986111 ([314422407899058274303,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head7Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 648147725985517666303, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock230Head7SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock230Head7SplitS1
    (nearEightLargeFirstNearBlock230Head7SplitTail))

theorem nearEightLargeFirstNearBlock230Head7 :
    ((squareFirstNearHeads230.drop 15).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads230.drop 15).take 1 = [(314422407899058274303, 648147725985517666303, 921302829984080986111)])
    nearEightLargeFirstNearBlock230Head7Split

theorem nearEightLargeFirstNearBlock230Head8 :
    ((squareFirstNearHeads230.drop 16).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head9 :
    ((squareFirstNearHeads230.drop 17).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head10 :
    ((squareFirstNearHeads230.drop 22).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Head11 :
    ((squareFirstNearHeads230.drop 23).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230Tail :
    (squareFirstNearHeads230.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock230 :
    squareFirstNearHeads230.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock230Head0
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock230Head1
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock230Head2
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock230Head3
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock230Head4
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstNearBlock230Head5
    (all_of_parent_slice (i := 14) (k := 1) nearEightLargeFirstNearBlock230Head6
    (all_of_parent_slice (i := 15) (k := 1) nearEightLargeFirstNearBlock230Head7
    (all_of_parent_slice (i := 16) (k := 1) nearEightLargeFirstNearBlock230Head8
    (all_of_parent_slice (i := 17) (k := 5) nearEightLargeFirstNearBlock230Head9
    (all_of_parent_slice (i := 22) (k := 1) nearEightLargeFirstNearBlock230Head10
    (all_of_parent_slice (i := 23) (k := 1) nearEightLargeFirstNearBlock230Head11
    (nearEightLargeFirstNearBlock230Tail))))))))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
