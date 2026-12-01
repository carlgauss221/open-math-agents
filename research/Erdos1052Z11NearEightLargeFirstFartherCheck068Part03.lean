import Erdos1052Z11NearEightLargeFirstFartherCheck068Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck067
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

theorem nearEightLargeFirstFartherBlock104Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock104Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock104Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock104Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 117845041088275939327, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock104Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock104Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock104Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock104Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock104Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstFartherBlock104Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstFartherBlock104Head0SplitS6
    (nearEightLargeFirstFartherBlock104Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock104Head0 :
    ((squareFirstFartherHeads104.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads104.drop 0).take 1 = [(104485412229994807747, 117845041088275939327, 342821937246779184127)])
    nearEightLargeFirstFartherBlock104Head0Split

theorem nearEightLargeFirstFartherBlock104Tail :
    (squareFirstFartherHeads104.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock104 :
    squareFirstFartherHeads104.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock104Head0
    (nearEightLargeFirstFartherBlock104Tail)

theorem nearEightLargeFirstFartherBlock105Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock105Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock105Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock105Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock105Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock105Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock105Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
