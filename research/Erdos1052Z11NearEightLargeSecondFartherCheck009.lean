import Erdos1052Z11NearEightLargeSecondFartherCheck009Batch3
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

theorem nearEightLargeSecondFartherBlock15Head0 :
    ((squareSecondFartherHeads15.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads15.drop 0).take 1 = [(70243201813508792023, 104485412229994807747, 8439961874473915773151)])
    nearEightLargeSecondFartherBlock15Head0Split

theorem nearEightLargeSecondFartherBlock15Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 9803234355530954362111 ([70243201813508792023,104485412229994807747,9803234355530954362111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 9803234355530954362111 ([70243201813508792023,104485412229994807747,9803234355530954362111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 9803234355530954362111 ([70243201813508792023,104485412229994807747,9803234355530954362111].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 9803234355530954362111 ([70243201813508792023,104485412229994807747,9803234355530954362111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 9803234355530954362111 ([70243201813508792023,104485412229994807747,9803234355530954362111].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 9803234355530954362111 ([70243201813508792023,104485412229994807747,9803234355530954362111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock15Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock15Head1SplitS1
    (nearEightLargeSecondFartherBlock15Head1SplitTail))

theorem nearEightLargeSecondFartherBlock15Head1 :
    ((squareSecondFartherHeads15.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads15.drop 1).take 1 = [(70243201813508792023, 104485412229994807747, 9803234355530954362111)])
    nearEightLargeSecondFartherBlock15Head1Split

theorem nearEightLargeSecondFartherBlock15Head2 :
    ((squareSecondFartherHeads15.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
