import Erdos1052Z11NearEightLargeFirstFartherCheck046Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck045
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

theorem nearEightLargeFirstFartherBlock74Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4380161736887551497871 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4380161736887551497871 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4380161736887551497871 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4380161736887551497871 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4380161736887551497871 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock74Head0SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock74Head0SplitS3SplitT1
    (nearEightLargeFirstFartherBlock74Head0SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock74Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock74Head0SplitS3Split)

theorem nearEightLargeFirstFartherBlock74Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 4633559988187553595391 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock74Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock74Head0SplitS4SplitT1
    (nearEightLargeFirstFartherBlock74Head0SplitS4SplitTail))

theorem nearEightLargeFirstFartherBlock74Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock74Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock74Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock74Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock74Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock74Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock74Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock74Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock74Head0SplitS5
    (nearEightLargeFirstFartherBlock74Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock74Head0 :
    ((squareFirstFartherHeads74.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads74.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 342821937246779184127)])
    nearEightLargeFirstFartherBlock74Head0Split

theorem nearEightLargeFirstFartherBlock74Tail :
    (squareFirstFartherHeads74.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74 :
    squareFirstFartherHeads74.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock74Head0
    (nearEightLargeFirstFartherBlock74Tail)

theorem nearEightLargeFirstFartherBlock75Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 383634630657928331263 1371287748987116736511 (extendProducts ([81018465710462545231,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
