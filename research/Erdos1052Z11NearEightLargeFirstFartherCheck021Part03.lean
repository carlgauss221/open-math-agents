import Erdos1052Z11NearEightLargeFirstFartherCheck021Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck020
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

theorem nearEightLargeFirstFartherBlock37Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 6586324892829310687651 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock37Head0SplitS5SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock37Head0SplitS5SplitT1
    (nearEightLargeFirstFartherBlock37Head0SplitS5SplitTail))

theorem nearEightLargeFirstFartherBlock37Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock37Head0SplitS5Split)

theorem nearEightLargeFirstFartherBlock37Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock37Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock37Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstFartherBlock37Head0SplitS8
    (nearEightLargeFirstFartherBlock37Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock37Head0 :
    ((squareFirstFartherHeads37.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads37.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 935394667426513682431)])
    nearEightLargeFirstFartherBlock37Head0Split

theorem nearEightLargeFirstFartherBlock37Tail :
    (squareFirstFartherHeads37.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock37 :
    squareFirstFartherHeads37.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock37Head0
    (nearEightLargeFirstFartherBlock37Tail)

theorem nearEightLargeFirstFartherBlock38Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
