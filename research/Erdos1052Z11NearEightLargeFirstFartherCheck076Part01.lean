import Erdos1052Z11NearEightLargeFirstFartherCheck076Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck075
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

theorem nearEightLargeFirstFartherBlock115Head0SplitS9SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS9SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS9SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS9Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 1371287748987116736511 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock115Head0SplitS9SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock115Head0SplitS9SplitT1
    (nearEightLargeFirstFartherBlock115Head0SplitS9SplitTail))

theorem nearEightLargeFirstFartherBlock115Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock115Head0SplitS9Split)

theorem nearEightLargeFirstFartherBlock115Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS11 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 17).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS9
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock115Head0SplitS10
    (all_of_parent_slice (i := 11) (k := 6) nearEightLargeFirstFartherBlock115Head0SplitS11
    (nearEightLargeFirstFartherBlock115Head0SplitTail))))))))))))

theorem nearEightLargeFirstFartherBlock115Head0 :
    ((squareFirstFartherHeads115.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads115.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 222800780807521697791)])
    nearEightLargeFirstFartherBlock115Head0Split

theorem nearEightLargeFirstFartherBlock115Tail :
    (squareFirstFartherHeads115.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115 :
    squareFirstFartherHeads115.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock115Head0
    (nearEightLargeFirstFartherBlock115Tail)

theorem nearEightLargeFirstFartherBlock116Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
