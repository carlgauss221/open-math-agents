import Erdos1052Z11NearEightLargeFirstNearCheck011Part00
import Erdos1052Z11NearEightLargeFirstNearCheck011Part01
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

theorem nearEightLargeFirstNearBlock16Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 6586324892829310687651 9803234355530954362111 ([111400390403704158943,6586324892829310687651,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 6586324892829310687651, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock16Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock16Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock16Head2SplitS2
    (nearEightLargeFirstNearBlock16Head2SplitTail)))

theorem nearEightLargeFirstNearBlock16Head2 :
    ((squareFirstNearHeads16.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads16.drop 5).take 1 = [(111400390403704158943, 6586324892829310687651, 9803234355530954362111)])
    nearEightLargeFirstNearBlock16Head2Split

theorem nearEightLargeFirstNearBlock16Head3 :
    ((squareFirstNearHeads16.drop 6).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 8439961874473915773151 9803234355530954362111 ([111400390403704158943,8439961874473915773151,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 8439961874473915773151, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock16Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock16Head4SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock16Head4SplitS2
    (nearEightLargeFirstNearBlock16Head4SplitTail)))

theorem nearEightLargeFirstNearBlock16Head4 :
    ((squareFirstNearHeads16.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads16.drop 11).take 1 = [(111400390403704158943, 8439961874473915773151, 9803234355530954362111)])
    nearEightLargeFirstNearBlock16Head4Split

theorem nearEightLargeFirstNearBlock16Head5 :
    ((squareFirstNearHeads16.drop 12).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Head6 :
    ((squareFirstNearHeads16.drop 19).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16Tail :
    (squareFirstNearHeads16.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock16 :
    squareFirstNearHeads16.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock16Head0
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock16Head1
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock16Head2
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock16Head3
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock16Head4
    (all_of_parent_slice (i := 12) (k := 7) nearEightLargeFirstNearBlock16Head5
    (all_of_parent_slice (i := 19) (k := 5) nearEightLargeFirstNearBlock16Head6
    (nearEightLargeFirstNearBlock16Tail)))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
