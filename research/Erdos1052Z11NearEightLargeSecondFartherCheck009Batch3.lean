import Erdos1052Z11NearEightLargeSecondFartherCheck009Batch2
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

theorem nearEightLargeSecondFartherBlock14Head3 :
    ((squareSecondFartherHeads14.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads14.drop 3).take 1 = [(70243201813508792023, 104485412229994807747, 7542082625862726303871)])
    nearEightLargeSecondFartherBlock14Head3Split

theorem nearEightLargeSecondFartherBlock14Tail :
    (squareSecondFartherHeads14.drop 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14 :
    squareSecondFartherHeads14.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock14Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock14Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock14Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock14Head3
    (nearEightLargeSecondFartherBlock14Tail))))

theorem nearEightLargeSecondFartherBlock15Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)).drop 0).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)).drop 10).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355530954362111 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 10) nearEightLargeSecondFartherBlock15Head0SplitS0SplitT0
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock15Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock15Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock15Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock15Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock15Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock15Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock15Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock15Head0SplitS2
    (nearEightLargeSecondFartherBlock15Head0SplitTail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
