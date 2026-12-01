import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck012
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

theorem nearEightLargeSecondNearBlock22Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [45546842632128360292351])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock22Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock22Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1729323243444820508671, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock22Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock22Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock22Head0SplitS6
    (nearEightLargeSecondNearBlock22Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock22Head0 :
    ((squareSecondNearHeads22.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads22.drop 0).take 1 = [(117845041088275939327, 1729323243444820508671, 3011361496229313396223)])
    nearEightLargeSecondNearBlock22Head0Split

theorem nearEightLargeSecondNearBlock22Tail :
    (squareSecondNearHeads22.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22 :
    squareSecondNearHeads22.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock22Head0
    (nearEightLargeSecondNearBlock22Tail)

theorem nearEightLargeSecondNearBlock23Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock23Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock23Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock23Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock23Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 9803234355530954362111 (extendProducts ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock23Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock23Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock23Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock23Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4380161736887551497871 ([117845041088275939327,1729323243444820508671,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock23Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
