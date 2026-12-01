import Erdos1052Z11NearEightLargeSecondFartherCheck019Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck018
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

theorem nearEightLargeSecondFartherBlock29Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 202913604079687311403, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock29Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock29Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock29Head2SplitS2
    (nearEightLargeSecondFartherBlock29Head2SplitTail)))

theorem nearEightLargeSecondFartherBlock29Head2 :
    ((squareSecondFartherHeads29.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads29.drop 2).take 1 = [(70243201813508792023, 202913604079687311403, 527497616439822516223)])
    nearEightLargeSecondFartherBlock29Head2Split

theorem nearEightLargeSecondFartherBlock29Head3 :
    ((squareSecondFartherHeads29.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 648147725985517666303 ([70243201813508792023,202913604079687311403,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 648147725985517666303 ([70243201813508792023,202913604079687311403,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 648147725985517666303 ([70243201813508792023,202913604079687311403,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 648147725985517666303 ([70243201813508792023,202913604079687311403,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head4SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 648147725985517666303 ([70243201813508792023,202913604079687311403,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 648147725985517666303 ([70243201813508792023,202913604079687311403,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 202913604079687311403, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock29Head4SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock29Head4SplitS1
    (nearEightLargeSecondFartherBlock29Head4SplitTail))

theorem nearEightLargeSecondFartherBlock29Head4 :
    ((squareSecondFartherHeads29.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads29.drop 4).take 1 = [(70243201813508792023, 202913604079687311403, 648147725985517666303)])
    nearEightLargeSecondFartherBlock29Head4Split

theorem nearEightLargeSecondFartherBlock29Head5 :
    ((squareSecondFartherHeads29.drop 5).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head6 :
    ((squareSecondFartherHeads29.drop 8).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Tail :
    (squareSecondFartherHeads29.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29 :
    squareSecondFartherHeads29.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock29Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock29Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock29Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock29Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock29Head4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock29Head5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeSecondFartherBlock29Head6
    (nearEightLargeSecondFartherBlock29Tail)))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
