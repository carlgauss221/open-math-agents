import Erdos1052Z11NearEightLargeFirstFartherCheck040Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck039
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

theorem nearEightLargeFirstFartherBlock64Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock64Head4SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 527497616439822516223 ([81018465710462545231,104485412229994807747,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock64Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 104485412229994807747, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock64Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock64Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock64Head4SplitS2
    (nearEightLargeFirstFartherBlock64Head4SplitTail)))

theorem nearEightLargeFirstFartherBlock64Head4 :
    ((squareFirstFartherHeads64.drop 22).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads64.drop 22).take 1 = [(81018465710462545231, 104485412229994807747, 527497616439822516223)])
    nearEightLargeFirstFartherBlock64Head4Split

theorem nearEightLargeFirstFartherBlock64Tail :
    (squareFirstFartherHeads64.drop 23).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock64 :
    squareFirstFartherHeads64.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 10) nearEightLargeFirstFartherBlock64Head0
    (all_of_parent_slice (i := 10) (k := 10) nearEightLargeFirstFartherBlock64Head1
    (all_of_parent_slice (i := 20) (k := 1) nearEightLargeFirstFartherBlock64Head2
    (all_of_parent_slice (i := 21) (k := 1) nearEightLargeFirstFartherBlock64Head3
    (all_of_parent_slice (i := 22) (k := 1) nearEightLargeFirstFartherBlock64Head4
    (nearEightLargeFirstFartherBlock64Tail)))))

theorem nearEightLargeFirstFartherBlock65Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1534538522631621049663 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1534538522631621049663 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
