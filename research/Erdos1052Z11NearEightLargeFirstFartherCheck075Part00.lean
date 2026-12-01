import Erdos1052Z11NearEightLargeFirstFartherCheck074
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

theorem nearEightLargeFirstFartherBlock114Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 ([111400390403704158943,117845041088275939327,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 202913604079687311403) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock114Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstFartherBlock114Head0SplitS7
    (nearEightLargeFirstFartherBlock114Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock114Head0 :
    ((squareFirstFartherHeads114.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads114.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 202913604079687311403)])
    nearEightLargeFirstFartherBlock114Head0Split

theorem nearEightLargeFirstFartherBlock114Tail :
    (squareFirstFartherHeads114.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock114 :
    squareFirstFartherHeads114.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock114Head0
    (nearEightLargeFirstFartherBlock114Tail)

theorem nearEightLargeFirstFartherBlock115Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock115Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 487300670404803166207 (extendProducts ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock115Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock115Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstFartherBlock115Head0SplitS0SplitT2
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock115Head0SplitS0SplitT3
    (nearEightLargeFirstFartherBlock115Head0SplitS0SplitTail))))

theorem nearEightLargeFirstFartherBlock115Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 ([111400390403704158943,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock115Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
