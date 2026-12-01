import Erdos1052Z11NearEightLargeFirstFartherCheck039Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck038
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

theorem nearEightLargeFirstFartherBlock62Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head3SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 342821937246779184127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock62Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock62Head3SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock62Head3SplitS2
    (nearEightLargeFirstFartherBlock62Head3SplitTail)))

theorem nearEightLargeFirstFartherBlock62Head3 :
    ((squareFirstFartherHeads62.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads62.drop 8).take 1 = [(70243201813508792023, 342821937246779184127, 487300670404803166207)])
    nearEightLargeFirstFartherBlock62Head3Split

theorem nearEightLargeFirstFartherBlock62Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 498650091216252698623 ([70243201813508792023,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 498650091216252698623 ([70243201813508792023,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 498650091216252698623 ([70243201813508792023,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 498650091216252698623 ([70243201813508792023,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head4SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 498650091216252698623 ([70243201813508792023,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 498650091216252698623 ([70243201813508792023,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 342821937246779184127, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock62Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstFartherBlock62Head4SplitS1
    (nearEightLargeFirstFartherBlock62Head4SplitTail))

theorem nearEightLargeFirstFartherBlock62Head4 :
    ((squareFirstFartherHeads62.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads62.drop 9).take 1 = [(70243201813508792023, 342821937246779184127, 498650091216252698623)])
    nearEightLargeFirstFartherBlock62Head4Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
