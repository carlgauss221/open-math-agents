import Erdos1052Z11NearEightLargeSecondFartherCheck010Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck009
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

theorem nearEightLargeSecondFartherBlock15Head3SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 891203123142730227457 ([70243201813508792023,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 891203123142730227457 ([70243201813508792023,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 891203123142730227457 ([70243201813508792023,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 891203123142730227457 ([70243201813508792023,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock15Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock15Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock15Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock15Head3SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondFartherBlock15Head3SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock15Head3SplitS5
    (nearEightLargeSecondFartherBlock15Head3SplitTail))))))

theorem nearEightLargeSecondFartherBlock15Head3 :
    ((squareSecondFartherHeads15.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads15.drop 7).take 1 = [(70243201813508792023, 117845041088275939327, 891203123142730227457)])
    nearEightLargeSecondFartherBlock15Head3Split

theorem nearEightLargeSecondFartherBlock15Tail :
    (squareSecondFartherHeads15.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock15 :
    squareSecondFartherHeads15.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock15Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock15Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock15Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock15Head3
    (nearEightLargeSecondFartherBlock15Tail))))

theorem nearEightLargeSecondFartherBlock16Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock16Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock16Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock16Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock16Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock16Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondFartherBlock16Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock16Head0SplitS0SplitT2
    (nearEightLargeSecondFartherBlock16Head0SplitS0SplitTail)))

theorem nearEightLargeSecondFartherBlock16Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock16Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
