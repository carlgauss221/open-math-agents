import Erdos1052Z11NearEightLargeFirstFartherCheck023Part03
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

theorem nearEightLargeFirstFartherBlock41Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock41Head0SplitS1SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 8).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock41Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock41Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock41Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock41Head0SplitS1SplitT1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock41Head0SplitS1SplitT2
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstFartherBlock41Head0SplitS1SplitT3
    (nearEightLargeFirstFartherBlock41Head0SplitS1SplitTail))))

theorem nearEightLargeFirstFartherBlock41Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock41Head0SplitS1Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
