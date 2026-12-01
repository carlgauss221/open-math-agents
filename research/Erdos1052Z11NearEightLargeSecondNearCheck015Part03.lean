import Erdos1052Z11NearEightLargeSecondNearCheck015Part00
import Erdos1052Z11NearEightLargeSecondNearCheck015Part01
import Erdos1052Z11NearEightLargeSecondNearCheck015Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck014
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

theorem nearEightLargeSecondNearBlock27Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock27Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock27Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 ([117845041088275939327,1994594657339799240703,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock27Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1994594657339799240703, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock27Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock27Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock27Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock27Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock27Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock27Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock27Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondNearBlock27Head0SplitS7
    (nearEightLargeSecondNearBlock27Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock27Head0 :
    ((squareSecondNearHeads27.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads27.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 3011361496229313396223)])
    nearEightLargeSecondNearBlock27Head0Split

theorem nearEightLargeSecondNearBlock27Tail :
    (squareSecondNearHeads27.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock27 :
    squareSecondNearHeads27.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock27Head0
    (nearEightLargeSecondNearBlock27Tail)

theorem nearEightLargeSecondNearBlock28Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 11).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock28Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock28Head0SplitS0SplitT1
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock28Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock28Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock28Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock28Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
