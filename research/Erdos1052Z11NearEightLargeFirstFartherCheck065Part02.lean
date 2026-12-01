import Erdos1052Z11NearEightLargeFirstFartherCheck065Part01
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

theorem nearEightLargeFirstFartherBlock99Head1SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock99Head1SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock99Head1SplitS2SplitT1
    (nearEightLargeFirstFartherBlock99Head1SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock99Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock99Head1SplitS2Split)

theorem nearEightLargeFirstFartherBlock99Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 342821937246779184127 ([104485412229994807747,111400390403704158943,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 111400390403704158943, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock99Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock99Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock99Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock99Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock99Head1SplitS4
    (nearEightLargeFirstFartherBlock99Head1SplitTail)))))

theorem nearEightLargeFirstFartherBlock99Head1 :
    ((squareFirstFartherHeads99.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads99.drop 1).take 1 = [(104485412229994807747, 111400390403704158943, 342821937246779184127)])
    nearEightLargeFirstFartherBlock99Head1Split

theorem nearEightLargeFirstFartherBlock99Tail :
    (squareFirstFartherHeads99.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock99 :
    squareFirstFartherHeads99.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock99Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock99Head1
    (nearEightLargeFirstFartherBlock99Tail))

theorem nearEightLargeFirstFartherBlock100Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 383634630657928331263 487300670404803166207 (extendProducts ([104485412229994807747,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
