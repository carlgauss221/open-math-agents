import Erdos1052Z11NearEightLargeFirstFartherCheck017Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck016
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

theorem nearEightLargeFirstFartherBlock31Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 6586324892829310687651 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)).drop 6).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 6586324892829310687651 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 6586324892829310687651 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 6586324892829310687651 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 6586324892829310687651 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock31Head0SplitS4SplitT0
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeFirstFartherBlock31Head0SplitS4SplitT1
    (nearEightLargeFirstFartherBlock31Head0SplitS4SplitTail))

theorem nearEightLargeFirstFartherBlock31Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock31Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock31Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 9803234355530954362111 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock31Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock31Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock31Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock31Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock31Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock31Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 111400390403704158943, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock31Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstFartherBlock31Head0SplitS7
    (all_of_parent_slice (i := 10) (k := 4) nearEightLargeFirstFartherBlock31Head0SplitS8
    (nearEightLargeFirstFartherBlock31Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock31Head0 :
    ((squareFirstFartherHeads31.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads31.drop 0).take 1 = [(70243201813508792023, 111400390403704158943, 1534538522631621049663)])
    nearEightLargeFirstFartherBlock31Head0Split

theorem nearEightLargeFirstFartherBlock31Tail :
    (squareFirstFartherHeads31.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31 :
    squareFirstFartherHeads31.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock31Head0
    (nearEightLargeFirstFartherBlock31Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
