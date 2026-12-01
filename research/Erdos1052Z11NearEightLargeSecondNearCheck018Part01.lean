import Erdos1052Z11NearEightLargeSecondNearCheck018Part00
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

theorem nearEightLargeSecondNearBlock32Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2721148123422585257983, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock32Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock32Head1SplitS1
    (nearEightLargeSecondNearBlock32Head1SplitTail))

theorem nearEightLargeSecondNearBlock32Head1 :
    ((squareSecondNearHeads32.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads32.drop 1).take 1 = [(117845041088275939327, 2721148123422585257983, 4380161736887551497871)])
    nearEightLargeSecondNearBlock32Head1Split

theorem nearEightLargeSecondNearBlock32Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 4633559988187553595391 ([117845041088275939327,2721148123422585257983,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock32Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2721148123422585257983, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock32Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock32Head2SplitS1
    (nearEightLargeSecondNearBlock32Head2SplitTail))

theorem nearEightLargeSecondNearBlock32Head2 :
    ((squareSecondNearHeads32.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads32.drop 2).take 1 = [(117845041088275939327, 2721148123422585257983, 4633559988187553595391)])
    nearEightLargeSecondNearBlock32Head2Split

theorem nearEightLargeSecondNearBlock32Head3 :
    ((squareSecondNearHeads32.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
