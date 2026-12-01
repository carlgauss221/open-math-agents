import Erdos1052Z11NearEightLargeFirstFartherCheck077Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck076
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

theorem nearEightLargeFirstFartherBlock116Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock116Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock116Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstFartherBlock116Head0SplitS8
    (nearEightLargeFirstFartherBlock116Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock116Head0 :
    ((squareFirstFartherHeads116.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads116.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 314422407899058274303)])
    nearEightLargeFirstFartherBlock116Head0Split

theorem nearEightLargeFirstFartherBlock116Tail :
    (squareFirstFartherHeads116.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock116 :
    squareFirstFartherHeads116.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock116Head0
    (nearEightLargeFirstFartherBlock116Tail)

theorem nearEightLargeFirstFartherBlock117Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 8).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock117Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstFartherBlock117Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock117Head0SplitS0SplitT2
    (all_of_parent_slice (i := 8) (k := 7) nearEightLargeFirstFartherBlock117Head0SplitS0SplitT3
    (nearEightLargeFirstFartherBlock117Head0SplitS0SplitTail))))

theorem nearEightLargeFirstFartherBlock117Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock117Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock117Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
