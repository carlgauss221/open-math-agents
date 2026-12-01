import Erdos1052Z11NearEightLargeFirstNearCheck039Part00
import Erdos1052Z11NearEightLargeFirstNearCheck039Part01
import Erdos1052Z11NearEightLargeFirstNearCheck039Part02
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

theorem nearEightLargeFirstNearBlock65Head2SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355525965987071 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock65Head2SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock65Head2SplitS2SplitT1
    (nearEightLargeFirstNearBlock65Head2SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock65Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [9803234355525965987071])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock65Head2SplitS2Split)

theorem nearEightLargeFirstNearBlock65Head2SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head2SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head2SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head2SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock65Head2SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock65Head2SplitS3SplitT1
    (nearEightLargeFirstNearBlock65Head2SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock65Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock65Head2SplitS3Split)

theorem nearEightLargeFirstNearBlock65Head2SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 3011361496229313396223 ([117845041088275939327,2721148123422585257983,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2721148123422585257983, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock65Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock65Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock65Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock65Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock65Head2SplitS4
    (nearEightLargeFirstNearBlock65Head2SplitTail)))))

theorem nearEightLargeFirstNearBlock65Head2 :
    ((squareFirstNearHeads65.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads65.drop 5).take 1 = [(117845041088275939327, 2721148123422585257983, 3011361496229313396223)])
    nearEightLargeFirstNearBlock65Head2Split

theorem nearEightLargeFirstNearBlock65Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head3SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2721148123422585257983 4380161736887551497871 ([117845041088275939327,2721148123422585257983,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock65Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2721148123422585257983, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock65Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstNearBlock65Head3SplitS1
    (nearEightLargeFirstNearBlock65Head3SplitTail))

theorem nearEightLargeFirstNearBlock65Head3 :
    ((squareFirstNearHeads65.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads65.drop 6).take 1 = [(117845041088275939327, 2721148123422585257983, 4380161736887551497871)])
    nearEightLargeFirstNearBlock65Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
