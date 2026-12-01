import Erdos1052Z11NearEightLargeSecondFartherCheck033Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck032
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

theorem nearEightLargeSecondFartherBlock52Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock52Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondFartherBlock52Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeSecondFartherBlock52Head0SplitS0SplitT2
    (nearEightLargeSecondFartherBlock52Head0SplitS0SplitTail)))

theorem nearEightLargeSecondFartherBlock52Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock52Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock52Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
