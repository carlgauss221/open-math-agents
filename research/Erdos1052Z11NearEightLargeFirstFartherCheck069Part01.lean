import Erdos1052Z11NearEightLargeFirstFartherCheck069Part00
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

theorem nearEightLargeFirstFartherBlock105Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 117845041088275939327, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock105Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock105Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock105Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock105Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock105Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock105Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock105Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstFartherBlock105Head0SplitS7
    (nearEightLargeFirstFartherBlock105Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock105Head0 :
    ((squareFirstFartherHeads105.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads105.drop 0).take 1 = [(104485412229994807747, 117845041088275939327, 383634630657928331263)])
    nearEightLargeFirstFartherBlock105Head0Split

theorem nearEightLargeFirstFartherBlock105Tail :
    (squareFirstFartherHeads105.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105 :
    squareFirstFartherHeads105.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock105Head0
    (nearEightLargeFirstFartherBlock105Tail)

theorem nearEightLargeFirstFartherBlock106Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 498650091216252698623 (extendProducts ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock106Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock106Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock106Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock106Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 487300670404803166207 ([104485412229994807747,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [498650091216252698623])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock106Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
