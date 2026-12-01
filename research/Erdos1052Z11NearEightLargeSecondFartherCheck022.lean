import Erdos1052Z11NearEightLargeSecondFartherCheck022Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck021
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

theorem nearEightLargeSecondFartherBlock33Head4SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 342821937246779184127, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock33Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock33Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock33Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondFartherBlock33Head4SplitS3
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock33Head4SplitS4
    (nearEightLargeSecondFartherBlock33Head4SplitTail)))))

theorem nearEightLargeSecondFartherBlock33Head4 :
    ((squareSecondFartherHeads33.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads33.drop 9).take 1 = [(70243201813508792023, 342821937246779184127, 383634630657928331263)])
    nearEightLargeSecondFartherBlock33Head4Split

theorem nearEightLargeSecondFartherBlock33Head5SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head5SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head5SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 487300670404803166207 ([70243201813508792023,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 342821937246779184127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock33Head5SplitS0
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondFartherBlock33Head5SplitS1
    (nearEightLargeSecondFartherBlock33Head5SplitTail))

theorem nearEightLargeSecondFartherBlock33Head5 :
    ((squareSecondFartherHeads33.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads33.drop 10).take 1 = [(70243201813508792023, 342821937246779184127, 487300670404803166207)])
    nearEightLargeSecondFartherBlock33Head5Split

theorem nearEightLargeSecondFartherBlock33Head6 :
    ((squareSecondFartherHeads33.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head7 :
    ((squareSecondFartherHeads33.drop 12).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head8 :
    ((squareSecondFartherHeads33.drop 15).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head9SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
