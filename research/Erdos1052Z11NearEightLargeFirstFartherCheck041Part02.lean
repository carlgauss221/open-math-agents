import Erdos1052Z11NearEightLargeFirstFartherCheck041Part01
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

theorem nearEightLargeFirstFartherBlock65Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 842465452428012702013 ([81018465710462545231,104485412229994807747,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 842465452428012702013 ([81018465710462545231,104485412229994807747,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock65Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 842465452428012702013 ([81018465710462545231,104485412229994807747,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 842465452428012702013 ([81018465710462545231,104485412229994807747,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock65Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 842465452428012702013 ([81018465710462545231,104485412229994807747,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 842465452428012702013 ([81018465710462545231,104485412229994807747,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock65Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 104485412229994807747, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock65Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock65Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock65Head1SplitS2
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock65Head1SplitS3
    (nearEightLargeFirstFartherBlock65Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock65Head1 :
    ((squareFirstFartherHeads65.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads65.drop 1).take 1 = [(81018465710462545231, 104485412229994807747, 842465452428012702013)])
    nearEightLargeFirstFartherBlock65Head1Split

theorem nearEightLargeFirstFartherBlock65Tail :
    (squareFirstFartherHeads65.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock65 :
    squareFirstFartherHeads65.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock65Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock65Head1
    (nearEightLargeFirstFartherBlock65Tail))

theorem nearEightLargeFirstFartherBlock66Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock66Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock66Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock66Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock66Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock66Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock66Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 921302829984080986111 ([81018465710462545231,104485412229994807747,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
