import Erdos1052Z11NearEightLargeSecondFartherCheck009Batch0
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

theorem nearEightLargeSecondFartherBlock14Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 4633559988187553595391 ([70243201813508792023,104485412229994807747,4633559988187553595391].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock14Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock14Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock14Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock14Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock14Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock14Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeSecondFartherBlock14Head0SplitS6
    (nearEightLargeSecondFartherBlock14Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock14Head0 :
    ((squareSecondFartherHeads14.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads14.drop 0).take 1 = [(70243201813508792023, 104485412229994807747, 4633559988187553595391)])
    nearEightLargeSecondFartherBlock14Head0Split

theorem nearEightLargeSecondFartherBlock14Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
