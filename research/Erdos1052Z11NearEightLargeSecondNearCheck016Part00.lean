import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck015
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

theorem nearEightLargeSecondNearBlock28Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock28Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock28Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4380161736887551497871 ([117845041088275939327,1994594657339799240703,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1994594657339799240703, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock28Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock28Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock28Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock28Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock28Head0SplitS4
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock28Head0SplitS5
    (nearEightLargeSecondNearBlock28Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock28Head0 :
    ((squareSecondNearHeads28.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads28.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 4380161736887551497871)])
    nearEightLargeSecondNearBlock28Head0Split

theorem nearEightLargeSecondNearBlock28Tail :
    (squareSecondNearHeads28.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock28 :
    squareSecondNearHeads28.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock28Head0
    (nearEightLargeSecondNearBlock28Tail)

theorem nearEightLargeSecondNearBlock29Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 4633559988187553595391 ([117845041088275939327,1994594657339799240703,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
