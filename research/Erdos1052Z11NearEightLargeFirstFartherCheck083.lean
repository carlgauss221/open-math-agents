import Erdos1052Z11NearEightLargeFirstFartherCheck083Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck082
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

theorem nearEightLargeFirstFartherBlock127Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 383634630657928331263 (extendProducts ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT3
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT5
    (all_of_parent_slice (i := 11) (k := 6) nearEightLargeFirstFartherBlock127Head0SplitS2SplitT6
    (nearEightLargeFirstFartherBlock127Head0SplitS2SplitTail)))))))

theorem nearEightLargeFirstFartherBlock127Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock127Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock127Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 487300670404803166207 (extendProducts ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 487300670404803166207 (extendProducts ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
