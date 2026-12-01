import Erdos1052Z11NearEightLargeFirstFartherCheck019Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck018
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

theorem nearEightLargeFirstFartherBlock34Head3 :
    ((squareFirstFartherHeads34.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock34Tail :
    (squareFirstFartherHeads34.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock34 :
    squareFirstFartherHeads34.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock34Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock34Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstFartherBlock34Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock34Head3
    (nearEightLargeFirstFartherBlock34Tail))))

theorem nearEightLargeFirstFartherBlock35Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 9).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4380161736887551497871 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4380161736887551497871) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstFartherBlock35Head0SplitS0SplitT0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock35Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock35Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [4380161736887551497871])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock35Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock35Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 11).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 4633559988187553595391 (extendProducts ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock35Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstFartherBlock35Head0SplitS1SplitT1
    (all_of_parent_slice (i := 11) (k := 3) nearEightLargeFirstFartherBlock35Head0SplitS1SplitT2
    (nearEightLargeFirstFartherBlock35Head0SplitS1SplitTail)))

theorem nearEightLargeFirstFartherBlock35Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock35Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
