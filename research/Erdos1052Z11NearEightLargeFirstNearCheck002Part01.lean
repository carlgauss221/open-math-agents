import Erdos1052Z11NearEightLargeFirstNearCheck002Part00
import Erdos1052Z11NearEightLargeFirstNearCheck001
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

theorem nearEightLargeFirstNearBlock3Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 2721148123422585257983, 39212932150208625594367) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock3Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock3Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock3Head1SplitS2
    (nearEightLargeFirstNearBlock3Head1SplitTail)))

theorem nearEightLargeFirstNearBlock3Head1 :
    ((squareFirstNearHeads3.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads3.drop 1).take 1 = [(111400390403704158943, 2721148123422585257983, 39212932150208625594367)])
    nearEightLargeFirstNearBlock3Head1Split

theorem nearEightLargeFirstNearBlock3Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 ([111400390403704158943,2721148123422585257983,45546842034530097485311].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 ([111400390403704158943,2721148123422585257983,45546842034530097485311].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 ([111400390403704158943,2721148123422585257983,45546842034530097485311].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 ([111400390403704158943,2721148123422585257983,45546842034530097485311].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 ([111400390403704158943,2721148123422585257983,45546842034530097485311].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 45546842034530097485311 ([111400390403704158943,2721148123422585257983,45546842034530097485311].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 2721148123422585257983, 45546842034530097485311) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock3Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock3Head2SplitS1
    (nearEightLargeFirstNearBlock3Head2SplitTail))

theorem nearEightLargeFirstNearBlock3Head2 :
    ((squareFirstNearHeads3.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads3.drop 2).take 1 = [(111400390403704158943, 2721148123422585257983, 45546842034530097485311)])
    nearEightLargeFirstNearBlock3Head2Split

theorem nearEightLargeFirstNearBlock3Head3 :
    ((squareFirstNearHeads3.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Tail :
    (squareFirstNearHeads3.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3 :
    squareFirstNearHeads3.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock3Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock3Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock3Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock3Head3
    (nearEightLargeFirstNearBlock3Tail))))

theorem nearEightLargeFirstNearBlock4Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 560660694985880372854783 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 560660694985880372854783)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 560660694985880372854783 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 560660694985880372854783)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock4Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 560660694985880372854783 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 560660694985880372854783)).drop 1).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 560660694985880372854783 (extendProducts ([111400390403704158943,3011361496229313396223,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 560660694985880372854783)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
