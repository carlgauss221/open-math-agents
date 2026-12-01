import Erdos1052Z11NearEightLargeFirstNearCheck004Part00
import Erdos1052Z11NearEightLargeFirstNearCheck004Part01
import Erdos1052Z11NearEightLargeFirstNearCheck002
import Erdos1052Z11NearEightLargeFirstNearCheck003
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

theorem nearEightLargeFirstNearBlock4Head0SplitS15SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock4Head0SplitS15SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock4Head0SplitS15SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock4Head0SplitS15Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 1254813997507323646333951 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 1254813997507323646333951) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock4Head0SplitS15SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock4Head0SplitS15SplitT1
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeFirstNearBlock4Head0SplitS15SplitT2
    (nearEightLargeFirstNearBlock4Head0SplitS15SplitTail)))

theorem nearEightLargeFirstNearBlock4Head0SplitS15 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 18).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 18).take 1 = [1254813997507323646333951])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock4Head0SplitS15Split)

theorem nearEightLargeFirstNearBlock4Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 19).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock4Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 3011361496229313396223, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS9
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS10
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS11
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS12
    (all_of_parent_slice (i := 13) (k := 4) nearEightLargeFirstNearBlock4Head0SplitS13
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS14
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeFirstNearBlock4Head0SplitS15
    (nearEightLargeFirstNearBlock4Head0SplitTail))))))))))))))))

theorem nearEightLargeFirstNearBlock4Head0 :
    ((squareFirstNearHeads4.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads4.drop 0).take 1 = [(111400390403704158943, 3011361496229313396223, 8439961874473915773151)])
    nearEightLargeFirstNearBlock4Head0Split

theorem nearEightLargeFirstNearBlock4Tail :
    (squareFirstNearHeads4.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock4 :
    squareFirstNearHeads4.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock4Head0
    (nearEightLargeFirstNearBlock4Tail)

theorem nearEightLargeFirstNearBlock5Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 60336654983836014215167 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 60336654983836014215167 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock5Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 60336654983836014215167 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 5).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 60336654983836014215167 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
