import Erdos1052Z11NearEightLargeFirstFartherCheck023Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck022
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

theorem nearEightLargeFirstFartherBlock40Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock40Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock40Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock40Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock40Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock40Head0SplitS1Split)

theorem nearEightLargeFirstFartherBlock40Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 1360574061077725959937) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock40Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock40Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock40Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock40Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstFartherBlock40Head0SplitS4
    (nearEightLargeFirstFartherBlock40Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock40Head0 :
    ((squareFirstFartherHeads40.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads40.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1360574061077725959937)])
    nearEightLargeFirstFartherBlock40Head0Split

theorem nearEightLargeFirstFartherBlock40Tail :
    (squareFirstFartherHeads40.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock40 :
    squareFirstFartherHeads40.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock40Head0
    (nearEightLargeFirstFartherBlock40Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
