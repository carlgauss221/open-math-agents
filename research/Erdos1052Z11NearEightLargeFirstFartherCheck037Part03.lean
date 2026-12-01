import Erdos1052Z11NearEightLargeFirstFartherCheck037Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck036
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

theorem nearEightLargeFirstFartherBlock60Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0SplitS2SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock60Head0SplitS2SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock60Head0SplitS2SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock60Head0SplitS2SplitT2
    (nearEightLargeFirstFartherBlock60Head0SplitS2SplitTail)))

theorem nearEightLargeFirstFartherBlock60Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock60Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock60Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 ([70243201813508792023,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 222800780807521697791, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock60Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock60Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock60Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock60Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock60Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstFartherBlock60Head0SplitS5
    (nearEightLargeFirstFartherBlock60Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock60Head0 :
    ((squareFirstFartherHeads60.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads60.drop 0).take 1 = [(70243201813508792023, 222800780807521697791, 498650091216252698623)])
    nearEightLargeFirstFartherBlock60Head0Split

theorem nearEightLargeFirstFartherBlock60Tail :
    (squareFirstFartherHeads60.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock60 :
    squareFirstFartherHeads60.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock60Head0
    (nearEightLargeFirstFartherBlock60Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
