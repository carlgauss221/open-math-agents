import Erdos1052Z11NearEightLargeFirstFartherCheck016Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck015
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

theorem nearEightLargeFirstFartherBlock29Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock29Head0SplitS2SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock29Head0SplitS2SplitT1
    (nearEightLargeFirstFartherBlock29Head0SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock29Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock29Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock29Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1360574061077725959937 ([70243201813508792023,111400390403704158943,1360574061077725959937].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 111400390403704158943, 1360574061077725959937) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock29Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock29Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock29Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock29Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock29Head0SplitS4
    (nearEightLargeFirstFartherBlock29Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock29Head0 :
    ((squareFirstFartherHeads29.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads29.drop 0).take 1 = [(70243201813508792023, 111400390403704158943, 1360574061077725959937)])
    nearEightLargeFirstFartherBlock29Head0Split

theorem nearEightLargeFirstFartherBlock29Tail :
    (squareFirstFartherHeads29.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock29 :
    squareFirstFartherHeads29.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock29Head0
    (nearEightLargeFirstFartherBlock29Tail)

theorem nearEightLargeFirstFartherBlock30Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1371287748987116736511 4633559988187553595391 (extendProducts ([70243201813508792023,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1371287748987116736511 4633559988187553595391 (extendProducts ([70243201813508792023,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
