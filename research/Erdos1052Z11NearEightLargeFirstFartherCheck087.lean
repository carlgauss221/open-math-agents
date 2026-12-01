import Erdos1052Z11NearEightLargeFirstFartherCheck087Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck086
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

theorem nearEightLargeFirstFartherBlock133Head5 :
    ((squareFirstFartherHeads133.drop 19).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Tail :
    (squareFirstFartherHeads133.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133 :
    squareFirstFartherHeads133.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstFartherBlock133Head0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock133Head1
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock133Head2
    (all_of_parent_slice (i := 11) (k := 7) nearEightLargeFirstFartherBlock133Head3
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeFirstFartherBlock133Head4
    (all_of_parent_slice (i := 19) (k := 5) nearEightLargeFirstFartherBlock133Head5
    (nearEightLargeFirstFartherBlock133Tail))))))

theorem nearEightLargeFirstFartherBlock134Head0 :
    ((squareFirstFartherHeads134.drop 0).take 17).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock134Head1 :
    ((squareFirstFartherHeads134.drop 17).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock134Head2 :
    ((squareFirstFartherHeads134.drop 18).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock134Tail :
    (squareFirstFartherHeads134.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock134 :
    squareFirstFartherHeads134.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 17) nearEightLargeFirstFartherBlock134Head0
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeFirstFartherBlock134Head1
    (all_of_parent_slice (i := 18) (k := 6) nearEightLargeFirstFartherBlock134Head2
    (nearEightLargeFirstFartherBlock134Tail)))

theorem nearEightLargeFirstFartherBlock135 :
    squareFirstFartherHeads135.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock136 :
    squareFirstFartherHeads136.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
