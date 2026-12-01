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

theorem nearEightLargeFirstFartherBlock42Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock42Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock42Head0SplitS3SplitT1
    (nearEightLargeFirstFartherBlock42Head0SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock42Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock42Head0SplitS3Split)

theorem nearEightLargeFirstFartherBlock42Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock42Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock42Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock42Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock42Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock42Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeFirstFartherBlock42Head0SplitS5
    (nearEightLargeFirstFartherBlock42Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock42Head0 :
    ((squareFirstFartherHeads42.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads42.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1534538522631621049663)])
    nearEightLargeFirstFartherBlock42Head0Split

theorem nearEightLargeFirstFartherBlock42Tail :
    (squareFirstFartherHeads42.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42 :
    squareFirstFartherHeads42.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock42Head0
    (nearEightLargeFirstFartherBlock42Tail)

theorem nearEightLargeFirstFartherBlock43Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 1994594657339799240703 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 1994594657339799240703 (extendProducts ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
