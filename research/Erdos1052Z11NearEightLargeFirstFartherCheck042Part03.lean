import Erdos1052Z11NearEightLargeFirstFartherCheck042Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck041
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock67Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock67Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock67Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock67Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock67Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock67Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstFartherBlock67Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstFartherBlock67Head0SplitS6
    (nearEightLargeFirstFartherBlock67Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock67Head0 :
    ((squareFirstFartherHeads67.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads67.drop 0).take 1 = [(81018465710462545231, 111400390403704158943, 383634630657928331263)])
    nearEightLargeFirstFartherBlock67Head0Split

theorem nearEightLargeFirstFartherBlock67Tail :
    (squareFirstFartherHeads67.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67 :
    squareFirstFartherHeads67.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock67Head0
    (nearEightLargeFirstFartherBlock67Tail)

theorem nearEightLargeFirstFartherBlock68Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1371287748987116736511 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock68Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock68Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock68Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock68Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock68Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock68Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1534538522631621049663 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock68Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock68Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock68Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock68Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock68Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
