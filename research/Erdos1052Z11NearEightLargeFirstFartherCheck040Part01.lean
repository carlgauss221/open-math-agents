import Erdos1052Z11NearEightLargeFirstFartherCheck040Part00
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

theorem nearEightLargeFirstFartherBlock63Head7 :
    ((squareFirstFartherHeads63.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head8 :
    ((squareFirstFartherHeads63.drop 12).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head9 :
    ((squareFirstFartherHeads63.drop 17).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head10 :
    ((squareFirstFartherHeads63.drop 18).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Tail :
    (squareFirstFartherHeads63.drop 23).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63 :
    squareFirstFartherHeads63.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock63Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock63Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock63Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock63Head3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock63Head4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock63Head5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock63Head6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstFartherBlock63Head7
    (all_of_parent_slice (i := 12) (k := 5) nearEightLargeFirstFartherBlock63Head8
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeFirstFartherBlock63Head9
    (all_of_parent_slice (i := 18) (k := 5) nearEightLargeFirstFartherBlock63Head10
    (nearEightLargeFirstFartherBlock63Tail)))))))))))

theorem nearEightLargeFirstFartherBlock64Head0 :
    ((squareFirstFartherHeads64.drop 0).take 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock64Head1 :
    ((squareFirstFartherHeads64.drop 10).take 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
