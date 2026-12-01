import Erdos1052Z11NearEightLargeFirstFartherCheck064Part01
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

theorem nearEightLargeFirstFartherBlock98Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 111400390403704158943, 202913604079687311403) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock98Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock98Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock98Head0SplitS2
    (nearEightLargeFirstFartherBlock98Head0SplitTail)))

theorem nearEightLargeFirstFartherBlock98Head0 :
    ((squareFirstFartherHeads98.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads98.drop 0).take 1 = [(104485412229994807747, 111400390403704158943, 202913604079687311403)])
    nearEightLargeFirstFartherBlock98Head0Split

theorem nearEightLargeFirstFartherBlock98Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock98Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock98Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock98Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock98Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock98Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock98Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 942757631008264484863 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 942757631008264484863 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 942757631008264484863 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 222800780807521697791 942757631008264484863 (extendProducts ([104485412229994807747,111400390403704158943,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
