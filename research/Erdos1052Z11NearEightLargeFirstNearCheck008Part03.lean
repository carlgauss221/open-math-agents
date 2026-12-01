import Erdos1052Z11NearEightLargeFirstNearCheck008Part00
import Erdos1052Z11NearEightLargeFirstNearCheck008Part01
import Erdos1052Z11NearEightLargeFirstNearCheck008Part02
import Erdos1052Z11NearEightLargeFirstNearCheck007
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

theorem nearEightLargeFirstNearBlock11Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 ([111400390403704158943,4380161736887551497871,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 ([111400390403704158943,4380161736887551497871,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock11Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 ([111400390403704158943,4380161736887551497871,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 ([111400390403704158943,4380161736887551497871,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock11Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 ([111400390403704158943,4380161736887551497871,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 ([111400390403704158943,4380161736887551497871,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock11Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 4380161736887551497871, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock11Head0SplitS6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock11Head0SplitS7
    (nearEightLargeFirstNearBlock11Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock11Head0 :
    ((squareFirstNearHeads11.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads11.drop 0).take 1 = [(111400390403704158943, 4380161736887551497871, 8439961874473915773151)])
    nearEightLargeFirstNearBlock11Head0Split

theorem nearEightLargeFirstNearBlock11Tail :
    (squareFirstNearHeads11.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock11 :
    squareFirstNearHeads11.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock11Head0
    (nearEightLargeFirstNearBlock11Tail)

theorem nearEightLargeFirstNearBlock12Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock12Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10884592478940280645777 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock12Head0SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock12Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock12Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock12Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [10884592478940280645777])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock12Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock12Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10953302443211727306751 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 9803234355530954362111 10953302443211727306751 (extendProducts ([111400390403704158943,4380161736887551497871,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
