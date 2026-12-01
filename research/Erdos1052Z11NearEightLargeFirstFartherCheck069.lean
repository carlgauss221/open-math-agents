import Erdos1052Z11NearEightLargeFirstFartherCheck069Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck068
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

theorem nearEightLargeFirstFartherBlock106Head4 :
    ((squareFirstFartherHeads106.drop 4).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Tail :
    (squareFirstFartherHeads106.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106 :
    squareFirstFartherHeads106.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock106Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock106Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock106Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock106Head3
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock106Head4
    (nearEightLargeFirstFartherBlock106Tail)))))

theorem nearEightLargeFirstFartherBlock107Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
