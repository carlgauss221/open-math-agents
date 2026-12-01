import Erdos1052Z11NearEightLargeFirstFartherCheck077Part02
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

theorem nearEightLargeFirstFartherBlock117Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 648147725985517666303 (extendProducts ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock117Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeFirstFartherBlock117Head0SplitS3SplitT1
    (nearEightLargeFirstFartherBlock117Head0SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock117Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock117Head0SplitS3Split)

theorem nearEightLargeFirstFartherBlock117Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 342821937246779184127 ([111400390403704158943,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock117Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock117Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock117Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock117Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock117Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstFartherBlock117Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock117Head0SplitS6
    (nearEightLargeFirstFartherBlock117Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock117Head0 :
    ((squareFirstFartherHeads117.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads117.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 342821937246779184127)])
    nearEightLargeFirstFartherBlock117Head0Split

theorem nearEightLargeFirstFartherBlock117Tail :
    (squareFirstFartherHeads117.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock117 :
    squareFirstFartherHeads117.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock117Head0
    (nearEightLargeFirstFartherBlock117Tail)

theorem nearEightLargeFirstFartherBlock118Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock118Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
