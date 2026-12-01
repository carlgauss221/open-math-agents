import Erdos1052Z11NearEightLargeFirstFartherCheck025Part01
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

theorem nearEightLargeFirstFartherBlock43Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 7).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2450808588881491496767 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock43Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstFartherBlock43Head0SplitS1SplitT1
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstFartherBlock43Head0SplitS1SplitT2
    (nearEightLargeFirstFartherBlock43Head0SplitS1SplitTail)))

theorem nearEightLargeFirstFartherBlock43Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock43Head0SplitS1Split)

theorem nearEightLargeFirstFartherBlock43Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock43Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock43Head0SplitS2SplitT1
    (nearEightLargeFirstFartherBlock43Head0SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock43Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock43Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock43Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock43Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock43Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock43Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock43Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock43Head0SplitS4
    (nearEightLargeFirstFartherBlock43Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock43Head0 :
    ((squareFirstFartherHeads43.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads43.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1684930904856882839551)])
    nearEightLargeFirstFartherBlock43Head0Split

theorem nearEightLargeFirstFartherBlock43Tail :
    (squareFirstFartherHeads43.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock43 :
    squareFirstFartherHeads43.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock43Head0
    (nearEightLargeFirstFartherBlock43Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
