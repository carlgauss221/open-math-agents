import Erdos1052Z11NearEightLargeSecondFartherCheck026Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck025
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

theorem nearEightLargeSecondFartherBlock39Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock39Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock39Head0SplitS6SplitT1
    (nearEightLargeSecondFartherBlock39Head0SplitS6SplitTail))

theorem nearEightLargeSecondFartherBlock39Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock39Head0SplitS6Split)

theorem nearEightLargeSecondFartherBlock39Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock39Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock39Head0SplitS7
    (all_of_parent_slice (i := 10) (k := 4) nearEightLargeSecondFartherBlock39Head0SplitS8
    (nearEightLargeSecondFartherBlock39Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock39Head0 :
    ((squareSecondFartherHeads39.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads39.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 383634630657928331263)])
    nearEightLargeSecondFartherBlock39Head0Split

theorem nearEightLargeSecondFartherBlock39Tail :
    (squareSecondFartherHeads39.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39 :
    squareSecondFartherHeads39.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock39Head0
    (nearEightLargeSecondFartherBlock39Tail)

theorem nearEightLargeSecondFartherBlock40Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
