import Erdos1052Z11NearEightLargeFirstNearCheck018Part00
import Erdos1052Z11NearEightLargeFirstNearCheck018Part01
import Erdos1052Z11NearEightLargeFirstNearCheck018Part02
import Erdos1052Z11NearEightLargeFirstNearCheck017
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

theorem nearEightLargeFirstNearBlock30Head1 :
    ((squareFirstNearHeads30.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads30.drop 1).take 1 = [(117845041088275939327, 1371287748987116736511, 13479447061990845223993)])
    nearEightLargeFirstNearBlock30Head1Split

theorem nearEightLargeFirstNearBlock30Head2 :
    ((squareFirstNearHeads30.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock30Head3 :
    ((squareFirstNearHeads30.drop 3).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock30Tail :
    (squareFirstNearHeads30.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock30 :
    squareFirstNearHeads30.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock30Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock30Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock30Head2
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock30Head3
    (nearEightLargeFirstNearBlock30Tail))))

theorem nearEightLargeFirstNearBlock31Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 2).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 7).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock31Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock31Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock31Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock31Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock31Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock31Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock31Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
