import Erdos1052Z11NearEightLargeFirstFartherCheck072Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck071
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

theorem nearEightLargeFirstFartherBlock111Head5 :
    ((squareFirstFartherHeads111.drop 13).take 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Tail :
    (squareFirstFartherHeads111.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111 :
    squareFirstFartherHeads111.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock111Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock111Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock111Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock111Head3
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstFartherBlock111Head4
    (all_of_parent_slice (i := 13) (k := 11) nearEightLargeFirstFartherBlock111Head5
    (nearEightLargeFirstFartherBlock111Tail))))))

theorem nearEightLargeFirstFartherBlock112 :
    squareFirstFartherHeads112.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
