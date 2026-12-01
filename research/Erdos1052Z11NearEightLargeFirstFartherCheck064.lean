import Erdos1052Z11NearEightLargeFirstFartherCheck064Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck063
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

theorem nearEightLargeFirstFartherBlock98Head1SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 111400390403704158943, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock98Head1SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstFartherBlock98Head1SplitS7
    (nearEightLargeFirstFartherBlock98Head1SplitTail))))))))

theorem nearEightLargeFirstFartherBlock98Head1 :
    ((squareFirstFartherHeads98.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads98.drop 1).take 1 = [(104485412229994807747, 111400390403704158943, 222800780807521697791)])
    nearEightLargeFirstFartherBlock98Head1Split

theorem nearEightLargeFirstFartherBlock98Tail :
    (squareFirstFartherHeads98.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98 :
    squareFirstFartherHeads98.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock98Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock98Head1
    (nearEightLargeFirstFartherBlock98Tail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
