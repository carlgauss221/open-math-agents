import Erdos1052Z11NearEightLargeSecondNearCheck006Part00
import Erdos1052Z11NearEightLargeSecondNearCheck006Part01
import Erdos1052Z11NearEightLargeSecondNearCheck006Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck005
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

theorem nearEightLargeSecondNearBlock11Head2 :
    ((squareSecondNearHeads11.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads11.drop 2).take 1 = [(117845041088275939327, 1534538522631621049663, 10953302443211727306751)])
    nearEightLargeSecondNearBlock11Head2Split

theorem nearEightLargeSecondNearBlock11Head3 :
    ((squareSecondNearHeads11.drop 3).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head4 :
    ((squareSecondNearHeads11.drop 5).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Tail :
    (squareSecondNearHeads11.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11 :
    squareSecondNearHeads11.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock11Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock11Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock11Head2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock11Head3
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock11Head4
    (nearEightLargeSecondNearBlock11Tail)))))

theorem nearEightLargeSecondNearBlock12Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock12Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock12Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock12Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock12Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock12Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock12Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock12Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock12Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock12Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock12Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 27869410607018449829887 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
