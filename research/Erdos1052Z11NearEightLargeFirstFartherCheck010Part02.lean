import Erdos1052Z11NearEightLargeFirstFartherCheck010Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck009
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

theorem nearEightLargeFirstFartherBlock19Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 342821937246779184127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock19Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock19Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock19Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock19Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock19Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock19Head0SplitS5
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeFirstFartherBlock19Head0SplitS6
    (nearEightLargeFirstFartherBlock19Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock19Head0 :
    ((squareFirstFartherHeads19.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads19.drop 0).take 1 = [(62331255119565671263, 342821937246779184127, 487300670404803166207)])
    nearEightLargeFirstFartherBlock19Head0Split

theorem nearEightLargeFirstFartherBlock19Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstFartherBlock19Head1SplitS1SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock19Head1SplitS1SplitT1
    (nearEightLargeFirstFartherBlock19Head1SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock19Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock19Head1SplitS1Split)

theorem nearEightLargeFirstFartherBlock19Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
