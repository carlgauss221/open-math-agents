import Erdos1052Z11NearEightLargeFirstFartherCheck006Part03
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

theorem nearEightLargeFirstFartherBlock13Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 842465452428012702013 ([62331255119565671263,222800780807521697791,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 842465452428012702013 ([62331255119565671263,222800780807521697791,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 842465452428012702013 ([62331255119565671263,222800780807521697791,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 842465452428012702013 ([62331255119565671263,222800780807521697791,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock13Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock13Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock13Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock13Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock13Head0SplitS4
    (nearEightLargeFirstFartherBlock13Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock13Head0 :
    ((squareFirstFartherHeads13.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads13.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 842465452428012702013)])
    nearEightLargeFirstFartherBlock13Head0Split

theorem nearEightLargeFirstFartherBlock13Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 921302829984080986111 935394667426513682431 (extendProducts ([62331255119565671263,222800780807521697791,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstFartherBlock13Head1SplitS0SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock13Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock13Head1SplitS0SplitTail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
