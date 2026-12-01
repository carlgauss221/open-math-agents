import Erdos1052Z11NearEightLargeFirstFartherCheck034Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck033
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

theorem nearEightLargeFirstFartherBlock56Head1 :
    ((squareFirstFartherHeads56.drop 1).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock56Head2 :
    ((squareFirstFartherHeads56.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock56Tail :
    (squareFirstFartherHeads56.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock56 :
    squareFirstFartherHeads56.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock56Head0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock56Head1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock56Head2
    (nearEightLargeFirstFartherBlock56Tail)))

theorem nearEightLargeFirstFartherBlock57Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 10).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock57Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock57Head0SplitS0SplitT1
    (all_of_parent_slice (i := 10) (k := 3) nearEightLargeFirstFartherBlock57Head0SplitS0SplitT2
    (nearEightLargeFirstFartherBlock57Head0SplitS0SplitTail)))

theorem nearEightLargeFirstFartherBlock57Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock57Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock57Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 498650091216252698623 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 498650091216252698623 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
