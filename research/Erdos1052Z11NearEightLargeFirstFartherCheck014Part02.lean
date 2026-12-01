import Erdos1052Z11NearEightLargeFirstFartherCheck014Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck013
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

theorem nearEightLargeFirstFartherBlock25Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock25Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock25Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock25Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 104485412229994807747, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock25Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock25Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock25Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstFartherBlock25Head0SplitS3
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock25Head0SplitS4
    (nearEightLargeFirstFartherBlock25Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock25Head0 :
    ((squareFirstFartherHeads25.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads25.drop 0).take 1 = [(70243201813508792023, 104485412229994807747, 3011361496229313396223)])
    nearEightLargeFirstFartherBlock25Head0Split

theorem nearEightLargeFirstFartherBlock25Tail :
    (squareFirstFartherHeads25.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock25 :
    squareFirstFartherHeads25.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock25Head0
    (nearEightLargeFirstFartherBlock25Tail)

theorem nearEightLargeFirstFartherBlock26Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock26Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock26Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock26Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock26Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock26Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock26Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)).drop 0).take 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071) = true := by
  exact all_of_parent_slice (i := 0) (k := 11) nearEightLargeFirstFartherBlock26Head0SplitS1SplitT0
    (nearEightLargeFirstFartherBlock26Head0SplitS1SplitTail)

theorem nearEightLargeFirstFartherBlock26Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [9803234355525965987071])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock26Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
