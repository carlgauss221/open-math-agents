import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck008
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem nearEightLargeSecondFartherBlock13Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock13Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock13Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock13Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock13Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock13Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock13Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock13Head1SplitS4
    (nearEightLargeSecondFartherBlock13Head1SplitTail)))))

theorem nearEightLargeSecondFartherBlock13Head1 :
    ((squareSecondFartherHeads13.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads13.drop 2).take 1 = [(70243201813508792023, 104485412229994807747, 3011361496229313396223)])
    nearEightLargeSecondFartherBlock13Head1Split

theorem nearEightLargeSecondFartherBlock13Tail :
    (squareSecondFartherHeads13.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock13 :
    squareSecondFartherHeads13.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock13Head0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock13Head1
    (nearEightLargeSecondFartherBlock13Tail))

theorem nearEightLargeSecondFartherBlock14Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 8439961874473915773151 (extendProducts ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock14Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock14Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock14Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock14Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock14Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock14Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
