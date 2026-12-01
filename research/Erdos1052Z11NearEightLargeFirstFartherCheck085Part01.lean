import Erdos1052Z11NearEightLargeFirstFartherCheck085Part00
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

theorem nearEightLargeFirstFartherBlock129Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 383634630657928331263 ([117845041088275939327,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock129Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock129Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock129Head0SplitS2
    (nearEightLargeFirstFartherBlock129Head0SplitTail)))

theorem nearEightLargeFirstFartherBlock129Head0 :
    ((squareFirstFartherHeads129.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads129.drop 0).take 1 = [(117845041088275939327, 177917354031751407391, 383634630657928331263)])
    nearEightLargeFirstFartherBlock129Head0Split

theorem nearEightLargeFirstFartherBlock129Head1 :
    ((squareFirstFartherHeads129.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129Head2 :
    ((squareFirstFartherHeads129.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129Tail :
    (squareFirstFartherHeads129.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock129 :
    squareFirstFartherHeads129.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock129Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock129Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock129Head2
    (nearEightLargeFirstFartherBlock129Tail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
