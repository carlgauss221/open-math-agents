import Erdos1052Z11NearEightLargeSecondFartherCheck025Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck024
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

theorem nearEightLargeSecondFartherBlock38Tail :
    (squareSecondFartherHeads38.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38 :
    squareSecondFartherHeads38.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock38Head0
    (nearEightLargeSecondFartherBlock38Tail)

theorem nearEightLargeSecondFartherBlock39Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 6).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock39Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock39Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondFartherBlock39Head0SplitS0SplitT2
    (all_of_parent_slice (i := 6) (k := 10) nearEightLargeSecondFartherBlock39Head0SplitS0SplitT3
    (nearEightLargeSecondFartherBlock39Head0SplitS0SplitTail))))

theorem nearEightLargeSecondFartherBlock39Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock39Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock39Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock39Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
