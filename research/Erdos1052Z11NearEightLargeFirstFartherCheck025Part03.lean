import Erdos1052Z11NearEightLargeFirstFartherCheck025Part02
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

theorem nearEightLargeFirstFartherBlock44Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 3).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock44Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 10) nearEightLargeFirstFartherBlock44Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock44Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock44Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock44Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock44Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock44Head0SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock44Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock44Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock44Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock44Head0SplitS1Split)

theorem nearEightLargeFirstFartherBlock44Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock44Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock44Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock44Head0SplitS2
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock44Head0SplitS3
    (nearEightLargeFirstFartherBlock44Head0SplitTail))))

theorem nearEightLargeFirstFartherBlock44Head0 :
    ((squareFirstFartherHeads44.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads44.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1994594657339799240703)])
    nearEightLargeFirstFartherBlock44Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
