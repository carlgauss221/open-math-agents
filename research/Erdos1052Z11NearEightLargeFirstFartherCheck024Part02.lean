import Erdos1052Z11NearEightLargeFirstFartherCheck024Part01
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

theorem nearEightLargeFirstFartherBlock41Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock41Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock41Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock41Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock41Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock41Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock41Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock41Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock41Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock41Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 8) nearEightLargeFirstFartherBlock41Head0SplitS7
    (nearEightLargeFirstFartherBlock41Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock41Head0 :
    ((squareFirstFartherHeads41.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads41.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1371287748987116736511)])
    nearEightLargeFirstFartherBlock41Head0Split

theorem nearEightLargeFirstFartherBlock41Tail :
    (squareFirstFartherHeads41.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock41 :
    squareFirstFartherHeads41.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock41Head0
    (nearEightLargeFirstFartherBlock41Tail)

theorem nearEightLargeFirstFartherBlock42Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 11).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock42Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock42Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock42Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock42Head0SplitS0SplitT2
    (all_of_parent_slice (i := 11) (k := 5) nearEightLargeFirstFartherBlock42Head0SplitS0SplitT3
    (nearEightLargeFirstFartherBlock42Head0SplitS0SplitTail))))

theorem nearEightLargeFirstFartherBlock42Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 ([70243201813508792023,117845041088275939327,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock42Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
