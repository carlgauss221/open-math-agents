import Erdos1052Z11NearEightLargeFirstFartherCheck038Part01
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

theorem nearEightLargeFirstFartherBlock61Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock61Head2SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock61Head2SplitS0SplitT1
    (nearEightLargeFirstFartherBlock61Head2SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock61Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock61Head2SplitS0Split)

theorem nearEightLargeFirstFartherBlock61Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock61Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 222800780807521697791, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock61Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock61Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock61Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock61Head2SplitS3
    (nearEightLargeFirstFartherBlock61Head2SplitTail))))

theorem nearEightLargeFirstFartherBlock61Head2 :
    ((squareFirstFartherHeads61.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads61.drop 2).take 1 = [(70243201813508792023, 222800780807521697791, 648147725985517666303)])
    nearEightLargeFirstFartherBlock61Head2Split

theorem nearEightLargeFirstFartherBlock61Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 842465452428012702013 ([70243201813508792023,222800780807521697791,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 842465452428012702013 ([70243201813508792023,222800780807521697791,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
