import Erdos1052Z11NearEightLargeFirstNearCheck009Part00
import Erdos1052Z11NearEightLargeFirstNearCheck008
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

theorem nearEightLargeFirstNearBlock12Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10884592478940280645777 ([111400390403704158943,4380161736887551497871,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10884592478940280645777 ([111400390403704158943,4380161736887551497871,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10884592478940280645777 ([111400390403704158943,4380161736887551497871,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10884592478940280645777 ([111400390403704158943,4380161736887551497871,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10884592478940280645777 ([111400390403704158943,4380161736887551497871,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10884592478940280645777 ([111400390403704158943,4380161736887551497871,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4380161736887551497871, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock12Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock12Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock12Head1SplitS2
    (nearEightLargeFirstNearBlock12Head1SplitTail)))

theorem nearEightLargeFirstNearBlock12Head1 :
    ((squareFirstNearHeads12.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads12.drop 1).take 1 = [(111400390403704158943, 4380161736887551497871, 10884592478940280645777)])
    nearEightLargeFirstNearBlock12Head1Split

theorem nearEightLargeFirstNearBlock12Tail :
    (squareFirstNearHeads12.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12 :
    squareFirstNearHeads12.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock12Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock12Head1
    (nearEightLargeFirstNearBlock12Tail))

theorem nearEightLargeFirstNearBlock13Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10953302443211727306751 ([111400390403704158943,4380161736887551497871,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10953302443211727306751 ([111400390403704158943,4380161736887551497871,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10953302443211727306751 ([111400390403704158943,4380161736887551497871,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10953302443211727306751 ([111400390403704158943,4380161736887551497871,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10953302443211727306751 ([111400390403704158943,4380161736887551497871,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 10953302443211727306751 ([111400390403704158943,4380161736887551497871,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock13Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4380161736887551497871, 10953302443211727306751) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock13Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock13Head0SplitS1
    (nearEightLargeFirstNearBlock13Head0SplitTail))

theorem nearEightLargeFirstNearBlock13Head0 :
    ((squareFirstNearHeads13.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads13.drop 0).take 1 = [(111400390403704158943, 4380161736887551497871, 10953302443211727306751)])
    nearEightLargeFirstNearBlock13Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
