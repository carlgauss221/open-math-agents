import Erdos1052Z11NearEightLargeFirstFartherCheck084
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

theorem nearEightLargeFirstFartherBlock128Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock128Head1SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock128Head1SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock128Head1SplitS0SplitT2
    (nearEightLargeFirstFartherBlock128Head1SplitS0SplitTail)))

theorem nearEightLargeFirstFartherBlock128Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock128Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock128Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 342821937246779184127 ([117845041088275939327,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock128Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock128Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock128Head1SplitS2
    (nearEightLargeFirstFartherBlock128Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock128Head1 :
    ((squareFirstFartherHeads128.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads128.drop 1).take 1 = [(117845041088275939327, 177917354031751407391, 342821937246779184127)])
    nearEightLargeFirstFartherBlock128Head1Split

theorem nearEightLargeFirstFartherBlock128Tail :
    (squareFirstFartherHeads128.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128 :
    squareFirstFartherHeads128.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock128Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock128Head1
    (nearEightLargeFirstFartherBlock128Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
