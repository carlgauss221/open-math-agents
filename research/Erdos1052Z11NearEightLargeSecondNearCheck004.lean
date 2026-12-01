import Erdos1052Z11NearEightLargeSecondNearCheck004Part00
import Erdos1052Z11NearEightLargeSecondNearCheck004Part01
import Erdos1052Z11NearEightLargeSecondNearCheck004Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck003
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

theorem nearEightLargeSecondNearBlock7Head2 :
    ((squareSecondNearHeads7.drop 2).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Tail :
    (squareSecondNearHeads7.drop 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7 :
    squareSecondNearHeads7.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock7Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock7Head1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock7Head2
    (nearEightLargeSecondNearBlock7Tail)))

theorem nearEightLargeSecondNearBlock8Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock8Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock8Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock8Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock8Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock8Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock8Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 2).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
