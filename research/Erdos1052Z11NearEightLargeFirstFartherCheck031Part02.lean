import Erdos1052Z11NearEightLargeFirstFartherCheck031Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck030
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

theorem nearEightLargeFirstFartherBlock51Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 177917354031751407391, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock51Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock51Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock51Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock51Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock51Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock51Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstFartherBlock51Head0SplitS6
    (nearEightLargeFirstFartherBlock51Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock51Head0 :
    ((squareFirstFartherHeads51.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads51.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 648147725985517666303)])
    nearEightLargeFirstFartherBlock51Head0Split

theorem nearEightLargeFirstFartherBlock51Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
