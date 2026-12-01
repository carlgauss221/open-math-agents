import Erdos1052Z11NearEightLargeFirstFartherCheck038Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck037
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

theorem nearEightLargeFirstFartherBlock61Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 222800780807521697791, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock61Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock61Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock61Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock61Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock61Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock61Head0SplitS5
    (nearEightLargeFirstFartherBlock61Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock61Head0 :
    ((squareFirstFartherHeads61.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads61.drop 0).take 1 = [(70243201813508792023, 222800780807521697791, 527497616439822516223)])
    nearEightLargeFirstFartherBlock61Head0Split

theorem nearEightLargeFirstFartherBlock61Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock61Head1SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstFartherBlock61Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock61Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock61Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock61Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock61Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 222800780807521697791, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock61Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock61Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock61Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock61Head1SplitS3
    (nearEightLargeFirstFartherBlock61Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock61Head1 :
    ((squareFirstFartherHeads61.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads61.drop 1).take 1 = [(70243201813508792023, 222800780807521697791, 574669824898593973831)])
    nearEightLargeFirstFartherBlock61Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
