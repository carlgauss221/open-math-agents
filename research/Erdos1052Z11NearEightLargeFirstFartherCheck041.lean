import Erdos1052Z11NearEightLargeFirstFartherCheck041Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck040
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

theorem nearEightLargeFirstFartherBlock66Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 942757631008264484863 ([81018465710462545231,104485412229994807747,942757631008264484863].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 104485412229994807747, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock66Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock66Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock66Head1SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock66Head1SplitS3
    (nearEightLargeFirstFartherBlock66Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock66Head1 :
    ((squareFirstFartherHeads66.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads66.drop 1).take 1 = [(81018465710462545231, 104485412229994807747, 942757631008264484863)])
    nearEightLargeFirstFartherBlock66Head1Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
