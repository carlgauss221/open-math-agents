import Erdos1052Z11NearEightLargeSecondFartherCheck020Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck019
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

theorem nearEightLargeSecondFartherBlock30Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock30Head0SplitS5SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock30Head0SplitS5SplitT1
    (nearEightLargeSecondFartherBlock30Head0SplitS5SplitTail))

theorem nearEightLargeSecondFartherBlock30Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock30Head0SplitS5Split)

theorem nearEightLargeSecondFartherBlock30Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock30Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock30Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock30Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock30Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock30Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock30Head0SplitS7
    (all_of_parent_slice (i := 10) (k := 4) nearEightLargeSecondFartherBlock30Head0SplitS8
    (nearEightLargeSecondFartherBlock30Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock30Head0 :
    ((squareSecondFartherHeads30.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads30.drop 0).take 1 = [(70243201813508792023, 222800780807521697791, 342821937246779184127)])
    nearEightLargeSecondFartherBlock30Head0Split

theorem nearEightLargeSecondFartherBlock30Tail :
    (squareSecondFartherHeads30.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock30 :
    squareSecondFartherHeads30.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock30Head0
    (nearEightLargeSecondFartherBlock30Tail)

theorem nearEightLargeSecondFartherBlock31Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock31Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
