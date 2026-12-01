import Erdos1052Z11NearEightLargeFirstFartherCheck042Part00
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

theorem nearEightLargeFirstFartherBlock66Head4 :
    ((squareFirstFartherHeads66.drop 4).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Head5 :
    ((squareFirstFartherHeads66.drop 6).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66Tail :
    (squareFirstFartherHeads66.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock66 :
    squareFirstFartherHeads66.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock66Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock66Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock66Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock66Head3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock66Head4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock66Head5
    (nearEightLargeFirstFartherBlock66Tail))))))

theorem nearEightLargeFirstFartherBlock67Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 9).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock67Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 4633559988187553595391 (extendProducts ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock67Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock67Head0SplitS1SplitT1
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock67Head0SplitS1SplitT2
    (nearEightLargeFirstFartherBlock67Head0SplitS1SplitTail)))

theorem nearEightLargeFirstFartherBlock67Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 ([81018465710462545231,111400390403704158943,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock67Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
