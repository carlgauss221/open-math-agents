import Erdos1052Z11NearEightLargeFirstFartherCheck064Part00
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

theorem nearEightLargeFirstFartherBlock97Head0SplitS10SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock97Head0SplitS10SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951)).drop 9).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock97Head0SplitS10SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock97Head0SplitS10Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 1254813997507323646333951 (extendProducts ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1254813997507323646333951) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock97Head0SplitS10SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock97Head0SplitS10SplitT1
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstFartherBlock97Head0SplitS10SplitT2
    (nearEightLargeFirstFartherBlock97Head0SplitS10SplitTail)))

theorem nearEightLargeFirstFartherBlock97Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).take 1 = [1254813997507323646333951])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock97Head0SplitS10Split)

theorem nearEightLargeFirstFartherBlock97Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 17).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 ([104485412229994807747,111400390403704158943,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock97Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 111400390403704158943, 177917354031751407391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock97Head0SplitS8
    (all_of_parent_slice (i := 10) (k := 6) nearEightLargeFirstFartherBlock97Head0SplitS9
    (all_of_parent_slice (i := 16) (k := 1) nearEightLargeFirstFartherBlock97Head0SplitS10
    (nearEightLargeFirstFartherBlock97Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock97Head0 :
    ((squareFirstFartherHeads97.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads97.drop 0).take 1 = [(104485412229994807747, 111400390403704158943, 177917354031751407391)])
    nearEightLargeFirstFartherBlock97Head0Split

theorem nearEightLargeFirstFartherBlock97Tail :
    (squareFirstFartherHeads97.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock97 :
    squareFirstFartherHeads97.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock97Head0
    (nearEightLargeFirstFartherBlock97Tail)

theorem nearEightLargeFirstFartherBlock98Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock98Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 202913604079687311403 ([104485412229994807747,111400390403704158943,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
