import Erdos1052Z11NearEightLargeFirstFartherCheck014Part02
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

theorem nearEightLargeFirstFartherBlock26Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock26Head0SplitS2SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock26Head0SplitS2SplitT1
    (nearEightLargeFirstFartherBlock26Head0SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock26Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock26Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock26Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 104485412229994807747, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock26Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock26Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock26Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock26Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock26Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock26Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeFirstFartherBlock26Head0SplitS6
    (nearEightLargeFirstFartherBlock26Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock26Head0 :
    ((squareFirstFartherHeads26.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads26.drop 0).take 1 = [(70243201813508792023, 104485412229994807747, 4633559988187553595391)])
    nearEightLargeFirstFartherBlock26Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
