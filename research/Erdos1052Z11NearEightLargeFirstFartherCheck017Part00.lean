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

theorem nearEightLargeFirstFartherBlock30Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1371287748987116736511 ([70243201813508792023,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1371287748987116736511 ([70243201813508792023,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock30Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1371287748987116736511 ([70243201813508792023,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1371287748987116736511 ([70243201813508792023,111400390403704158943,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock30Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 111400390403704158943, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock30Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock30Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstFartherBlock30Head0SplitS8
    (nearEightLargeFirstFartherBlock30Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock30Head0 :
    ((squareFirstFartherHeads30.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads30.drop 0).take 1 = [(70243201813508792023, 111400390403704158943, 1371287748987116736511)])
    nearEightLargeFirstFartherBlock30Head0Split

theorem nearEightLargeFirstFartherBlock30Tail :
    (squareFirstFartherHeads30.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock30 :
    squareFirstFartherHeads30.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock30Head0
    (nearEightLargeFirstFartherBlock30Tail)

theorem nearEightLargeFirstFartherBlock31Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4380161736887551497871 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock31Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock31Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock31Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock31Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock31Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock31Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4633559988187553595391 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4633559988187553595391 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock31Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4633559988187553595391 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1534538522631621049663 4633559988187553595391 (extendProducts ([70243201813508792023,111400390403704158943,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
