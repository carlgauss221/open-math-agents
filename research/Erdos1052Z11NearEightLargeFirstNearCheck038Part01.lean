import Erdos1052Z11NearEightLargeFirstNearCheck038Part00
import Erdos1052Z11NearEightLargeFirstNearCheck037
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

theorem nearEightLargeFirstNearBlock62Head2 :
    ((squareFirstNearHeads62.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62Tail :
    (squareFirstNearHeads62.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock62 :
    squareFirstNearHeads62.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock62Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock62Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock62Head2
    (nearEightLargeFirstNearBlock62Tail)))

theorem nearEightLargeFirstNearBlock63Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock63Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock63Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock63Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock63Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock63Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock63Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock63Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock63Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock63Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
