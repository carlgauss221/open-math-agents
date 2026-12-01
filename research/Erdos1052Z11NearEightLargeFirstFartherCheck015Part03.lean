import Erdos1052Z11NearEightLargeFirstFartherCheck015Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck014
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

theorem nearEightLargeFirstFartherBlock27Head3 :
    ((squareFirstFartherHeads27.drop 3).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head4 :
    ((squareFirstFartherHeads27.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Tail :
    (squareFirstFartherHeads27.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27 :
    squareFirstFartherHeads27.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock27Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock27Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock27Head2
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstFartherBlock27Head3
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock27Head4
    (nearEightLargeFirstFartherBlock27Tail)))))

theorem nearEightLargeFirstFartherBlock28Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock28Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock28Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock28Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock28Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock28Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock28Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock28Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock28Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock28Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1197513616878056488663 ([70243201813508792023,111400390403704158943,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
