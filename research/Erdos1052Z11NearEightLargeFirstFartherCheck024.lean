import Erdos1052Z11NearEightLargeFirstFartherCheck024Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck023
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

theorem nearEightLargeFirstFartherBlock42Head0SplitS2SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock42Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstFartherBlock42Head0SplitS2SplitT1
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock42Head0SplitS2SplitT2
    (nearEightLargeFirstFartherBlock42Head0SplitS2SplitTail)))

theorem nearEightLargeFirstFartherBlock42Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock42Head0SplitS2Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
