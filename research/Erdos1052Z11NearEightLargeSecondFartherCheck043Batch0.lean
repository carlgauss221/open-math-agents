import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck042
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

theorem nearEightLargeSecondFartherBlock65Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 202913604079687311403 314422407899058274303 ([117845041088275939327,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (117845041088275939327, 202913604079687311403, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock65Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock65Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondFartherBlock65Head1SplitS2
    (nearEightLargeSecondFartherBlock65Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock65Head1 :
    ((squareSecondFartherHeads65.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads65.drop 1).take 1 = [(117845041088275939327, 202913604079687311403, 314422407899058274303)])
    nearEightLargeSecondFartherBlock65Head1Split

theorem nearEightLargeSecondFartherBlock65Head2 :
    ((squareSecondFartherHeads65.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Head3 :
    ((squareSecondFartherHeads65.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65Tail :
    (squareSecondFartherHeads65.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock65 :
    squareSecondFartherHeads65.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock65Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock65Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock65Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock65Head3
    (nearEightLargeSecondFartherBlock65Tail))))

theorem nearEightLargeSecondFartherBlock66Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock66Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
