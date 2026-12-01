import Erdos1052Z11NearEightLargeFirstFartherCheck022Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck021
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

theorem nearEightLargeFirstFartherBlock38Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock38Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock38Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock38Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 17).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 ([70243201813508792023,117845041088275939327,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock38Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock38Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeFirstFartherBlock38Head0SplitS9
    (all_of_parent_slice (i := 11) (k := 6) nearEightLargeFirstFartherBlock38Head0SplitS10
    (nearEightLargeFirstFartherBlock38Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock38Head0 :
    ((squareFirstFartherHeads38.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads38.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 942757631008264484863)])
    nearEightLargeFirstFartherBlock38Head0Split

theorem nearEightLargeFirstFartherBlock38Tail :
    (squareFirstFartherHeads38.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock38 :
    squareFirstFartherHeads38.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock38Head0
    (nearEightLargeFirstFartherBlock38Tail)

theorem nearEightLargeFirstFartherBlock39Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock39Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock39Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock39Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock39Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock39Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock39Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock39Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 ([70243201813508792023,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock39Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
