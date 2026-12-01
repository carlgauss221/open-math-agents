import Erdos1052Z11NearEightLargeFirstNearCheck032Part00
import Erdos1052Z11NearEightLargeFirstNearCheck032Part01
import Erdos1052Z11NearEightLargeFirstNearCheck032Part02
import Erdos1052Z11NearEightLargeFirstNearCheck031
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

theorem nearEightLargeFirstNearBlock52Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1729323243444820508671, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock52Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock52Head1SplitS1
    (nearEightLargeFirstNearBlock52Head1SplitTail))

theorem nearEightLargeFirstNearBlock52Head1 :
    ((squareFirstNearHeads52.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads52.drop 1).take 1 = [(117845041088275939327, 1729323243444820508671, 9803234355530954362111)])
    nearEightLargeFirstNearBlock52Head1Split

theorem nearEightLargeFirstNearBlock52Head2 :
    ((squareFirstNearHeads52.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52Tail :
    (squareFirstNearHeads52.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock52 :
    squareFirstNearHeads52.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock52Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock52Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock52Head2
    (nearEightLargeFirstNearBlock52Tail)))

theorem nearEightLargeFirstNearBlock53Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
