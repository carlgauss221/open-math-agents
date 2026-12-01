import Erdos1052Z11NearEightLargeFirstNearCheck038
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

theorem nearEightLargeFirstNearBlock64Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2450808588881491496767, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock64Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock64Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock64Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock64Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock64Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock64Head0SplitS5
    (nearEightLargeFirstNearBlock64Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock64Head0 :
    ((squareFirstNearHeads64.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads64.drop 0).take 1 = [(117845041088275939327, 2450808588881491496767, 3011361496229313396223)])
    nearEightLargeFirstNearBlock64Head0Split

theorem nearEightLargeFirstNearBlock64Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4380161736887551497871 ([117845041088275939327,2450808588881491496767,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4380161736887551497871 ([117845041088275939327,2450808588881491496767,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4380161736887551497871 ([117845041088275939327,2450808588881491496767,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4380161736887551497871 ([117845041088275939327,2450808588881491496767,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4380161736887551497871 ([117845041088275939327,2450808588881491496767,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 4380161736887551497871 ([117845041088275939327,2450808588881491496767,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2450808588881491496767, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock64Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeFirstNearBlock64Head1SplitS1
    (nearEightLargeFirstNearBlock64Head1SplitTail))

theorem nearEightLargeFirstNearBlock64Head1 :
    ((squareFirstNearHeads64.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads64.drop 1).take 1 = [(117845041088275939327, 2450808588881491496767, 4380161736887551497871)])
    nearEightLargeFirstNearBlock64Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
