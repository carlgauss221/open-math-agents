import Erdos1052Z11NearEightLargeFirstFartherCheck041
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

theorem nearEightLargeFirstFartherBlock66Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1371287748987116736511 ([81018465710462545231,104485412229994807747,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 104485412229994807747, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock66Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock66Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock66Head2SplitS2
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock66Head2SplitS3
    (nearEightLargeFirstFartherBlock66Head2SplitTail))))

theorem nearEightLargeFirstFartherBlock66Head2 :
    ((squareFirstFartherHeads66.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads66.drop 2).take 1 = [(81018465710462545231, 104485412229994807747, 1371287748987116736511)])
    nearEightLargeFirstFartherBlock66Head2Split

theorem nearEightLargeFirstFartherBlock66Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1534538522631621049663 ([81018465710462545231,104485412229994807747,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1534538522631621049663 ([81018465710462545231,104485412229994807747,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1534538522631621049663 ([81018465710462545231,104485412229994807747,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1534538522631621049663 ([81018465710462545231,104485412229994807747,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1534538522631621049663 ([81018465710462545231,104485412229994807747,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 1534538522631621049663 ([81018465710462545231,104485412229994807747,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 104485412229994807747, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock66Head3SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstFartherBlock66Head3SplitS1
    (nearEightLargeFirstFartherBlock66Head3SplitTail))

theorem nearEightLargeFirstFartherBlock66Head3 :
    ((squareFirstFartherHeads66.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads66.drop 3).take 1 = [(81018465710462545231, 104485412229994807747, 1534538522631621049663)])
    nearEightLargeFirstFartherBlock66Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
