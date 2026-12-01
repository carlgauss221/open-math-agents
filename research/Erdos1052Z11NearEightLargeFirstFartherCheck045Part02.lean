import Erdos1052Z11NearEightLargeFirstFartherCheck045Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck044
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

theorem nearEightLargeFirstFartherBlock72Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1197513616878056488663 ([81018465710462545231,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1197513616878056488663 ([81018465710462545231,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1197513616878056488663 ([81018465710462545231,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1197513616878056488663 ([81018465710462545231,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock72Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeFirstFartherBlock72Head1SplitS1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock72Head1SplitS2
    (nearEightLargeFirstFartherBlock72Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock72Head1 :
    ((squareFirstFartherHeads72.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads72.drop 1).take 1 = [(81018465710462545231, 111400390403704158943, 1197513616878056488663)])
    nearEightLargeFirstFartherBlock72Head1Split

theorem nearEightLargeFirstFartherBlock72Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1371287748987116736511 ([81018465710462545231,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1371287748987116736511 ([81018465710462545231,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1371287748987116736511 ([81018465710462545231,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1371287748987116736511 ([81018465710462545231,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1371287748987116736511 ([81018465710462545231,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 1371287748987116736511 ([81018465710462545231,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock72Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock72Head2SplitS1
    (nearEightLargeFirstFartherBlock72Head2SplitTail))

theorem nearEightLargeFirstFartherBlock72Head2 :
    ((squareFirstFartherHeads72.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads72.drop 2).take 1 = [(81018465710462545231, 111400390403704158943, 1371287748987116736511)])
    nearEightLargeFirstFartherBlock72Head2Split

theorem nearEightLargeFirstFartherBlock72Head3 :
    ((squareFirstFartherHeads72.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Head4 :
    ((squareFirstFartherHeads72.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72Tail :
    (squareFirstFartherHeads72.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock72 :
    squareFirstFartherHeads72.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock72Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock72Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock72Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock72Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock72Head4
    (nearEightLargeFirstFartherBlock72Tail)))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
