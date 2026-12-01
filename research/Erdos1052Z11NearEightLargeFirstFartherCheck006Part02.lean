import Erdos1052Z11NearEightLargeFirstFartherCheck006Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck005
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

theorem nearEightLargeFirstFartherBlock12Head1SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock12Head1SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock12Head1SplitS3SplitT1
    (nearEightLargeFirstFartherBlock12Head1SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock12Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock12Head1SplitS3Split)

theorem nearEightLargeFirstFartherBlock12Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 ([62331255119565671263,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock12Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock12Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock12Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock12Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock12Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock12Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock12Head1SplitS6
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstFartherBlock12Head1SplitS7
    (nearEightLargeFirstFartherBlock12Head1SplitTail))))))))

theorem nearEightLargeFirstFartherBlock12Head1 :
    ((squareFirstFartherHeads12.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads12.drop 1).take 1 = [(62331255119565671263, 222800780807521697791, 648147725985517666303)])
    nearEightLargeFirstFartherBlock12Head1Split

theorem nearEightLargeFirstFartherBlock12Tail :
    (squareFirstFartherHeads12.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock12 :
    squareFirstFartherHeads12.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock12Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock12Head1
    (nearEightLargeFirstFartherBlock12Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
