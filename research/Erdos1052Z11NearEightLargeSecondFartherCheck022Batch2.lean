import Erdos1052Z11NearEightLargeSecondFartherCheck022Batch1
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

theorem nearEightLargeSecondFartherBlock33Head1 :
    ((squareSecondFartherHeads33.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads33.drop 1).take 1 = [(70243201813508792023, 222800780807521697791, 891203123142730227457)])
    nearEightLargeSecondFartherBlock33Head1Split

theorem nearEightLargeSecondFartherBlock33Head2 :
    ((squareSecondFartherHeads33.drop 2).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head3 :
    ((squareSecondFartherHeads33.drop 5).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock33Head4SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondFartherBlock33Head4SplitS0SplitT1
    (nearEightLargeSecondFartherBlock33Head4SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock33Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock33Head4SplitS0Split)

theorem nearEightLargeSecondFartherBlock33Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head4SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
