import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck017
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock32Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock32Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock32Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock32Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock32Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock32Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock32Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondNearBlock32Head0SplitS2SplitT0
    (nearEightLargeSecondNearBlock32Head0SplitS2SplitTail)

theorem nearEightLargeSecondNearBlock32Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock32Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock32Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2721148123422585257983, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock32Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock32Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock32Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock32Head0SplitS3
    (nearEightLargeSecondNearBlock32Head0SplitTail))))

theorem nearEightLargeSecondNearBlock32Head0 :
    ((squareSecondNearHeads32.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads32.drop 0).take 1 = [(117845041088275939327, 2721148123422585257983, 3011361496229313396223)])
    nearEightLargeSecondNearBlock32Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
