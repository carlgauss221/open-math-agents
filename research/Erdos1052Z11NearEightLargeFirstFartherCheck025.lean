import Erdos1052Z11NearEightLargeFirstFartherCheck025Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck024
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock44Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 2450808588881491496767 ([70243201813508792023,117845041088275939327,2450808588881491496767].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 2450808588881491496767 ([70243201813508792023,117845041088275939327,2450808588881491496767].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 2450808588881491496767 ([70243201813508792023,117845041088275939327,2450808588881491496767].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 2450808588881491496767 ([70243201813508792023,117845041088275939327,2450808588881491496767].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 2450808588881491496767 ([70243201813508792023,117845041088275939327,2450808588881491496767].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 2450808588881491496767 ([70243201813508792023,117845041088275939327,2450808588881491496767].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 2450808588881491496767) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock44Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock44Head1SplitS1
    (nearEightLargeFirstFartherBlock44Head1SplitTail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
