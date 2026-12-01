import Erdos1052Z11NearEightLargeFirstFartherCheck065Part00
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

theorem nearEightLargeFirstFartherBlock99Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 314422407899058274303 ([104485412229994807747,111400390403704158943,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 314422407899058274303 ([104485412229994807747,111400390403704158943,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 314422407899058274303 ([104485412229994807747,111400390403704158943,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 314422407899058274303 ([104485412229994807747,111400390403704158943,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 111400390403704158943, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock99Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock99Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock99Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock99Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock99Head0SplitS4
    (nearEightLargeFirstFartherBlock99Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock99Head0 :
    ((squareFirstFartherHeads99.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads99.drop 0).take 1 = [(104485412229994807747, 111400390403704158943, 314422407899058274303)])
    nearEightLargeFirstFartherBlock99Head0Split

theorem nearEightLargeFirstFartherBlock99Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 383634630657928331263 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock99Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock99Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock99Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock99Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock99Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock99Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock99Head1SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeFirstFartherBlock99Head1SplitS1SplitT1
    (nearEightLargeFirstFartherBlock99Head1SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock99Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock99Head1SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
