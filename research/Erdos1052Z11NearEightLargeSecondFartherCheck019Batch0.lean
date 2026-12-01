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

theorem nearEightLargeSecondFartherBlock28Head2SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head2SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 202913604079687311403, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock28Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock28Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock28Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock28Head2SplitS3
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondFartherBlock28Head2SplitS4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock28Head2SplitS5
    (nearEightLargeSecondFartherBlock28Head2SplitTail))))))

theorem nearEightLargeSecondFartherBlock28Head2 :
    ((squareSecondFartherHeads28.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads28.drop 5).take 1 = [(70243201813508792023, 202913604079687311403, 342821937246779184127)])
    nearEightLargeSecondFartherBlock28Head2Split

theorem nearEightLargeSecondFartherBlock28Tail :
    (squareSecondFartherHeads28.drop 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28 :
    squareSecondFartherHeads28.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock28Head0
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock28Head1
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock28Head2
    (nearEightLargeSecondFartherBlock28Tail)))

theorem nearEightLargeSecondFartherBlock29Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock29Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock29Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock29Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock29Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock29Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock29Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
