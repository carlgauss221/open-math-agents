import Erdos1052Z11NearEightLargeFirstNearCheck011Part00
import Erdos1052Z11NearEightLargeFirstNearCheck010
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

theorem nearEightLargeFirstNearBlock16Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 9803234355530954362111 (extendProducts ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock16Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock16Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock16Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock16Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock16Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock16Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 8439961874473915773151 ([111400390403704158943,6586324892829310687651,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 6586324892829310687651, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock16Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock16Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock16Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock16Head1SplitS3
    (nearEightLargeFirstNearBlock16Head1SplitTail))))

theorem nearEightLargeFirstNearBlock16Head1 :
    ((squareFirstNearHeads16.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads16.drop 4).take 1 = [(111400390403704158943, 6586324892829310687651, 8439961874473915773151)])
    nearEightLargeFirstNearBlock16Head1Split

theorem nearEightLargeFirstNearBlock16Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
