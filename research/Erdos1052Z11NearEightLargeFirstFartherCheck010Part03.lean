import Erdos1052Z11NearEightLargeFirstFartherCheck010Part02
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

theorem nearEightLargeFirstFartherBlock19Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 498650091216252698623 ([62331255119565671263,342821937246779184127,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 342821937246779184127, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock19Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock19Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock19Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock19Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock19Head1SplitS4
    (nearEightLargeFirstFartherBlock19Head1SplitTail)))))

theorem nearEightLargeFirstFartherBlock19Head1 :
    ((squareFirstFartherHeads19.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads19.drop 1).take 1 = [(62331255119565671263, 342821937246779184127, 498650091216252698623)])
    nearEightLargeFirstFartherBlock19Head1Split

theorem nearEightLargeFirstFartherBlock19Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock19Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock19Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock19Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock19Head2SplitS3
    (nearEightLargeFirstFartherBlock19Head2SplitTail))))

theorem nearEightLargeFirstFartherBlock19Head2 :
    ((squareFirstFartherHeads19.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads19.drop 2).take 1 = [(62331255119565671263, 342821937246779184127, 574669824898593973831)])
    nearEightLargeFirstFartherBlock19Head2Split

theorem nearEightLargeFirstFartherBlock19Tail :
    (squareFirstFartherHeads19.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock19 :
    squareFirstFartherHeads19.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock19Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock19Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock19Head2
    (nearEightLargeFirstFartherBlock19Tail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
