import Erdos1052Z11NearEightLargeFirstFartherCheck005Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck004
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

theorem nearEightLargeFirstFartherBlock11Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock11Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock11Head0SplitS5SplitT1
    (nearEightLargeFirstFartherBlock11Head0SplitS5SplitTail))

theorem nearEightLargeFirstFartherBlock11Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock11Head0SplitS5Split)

theorem nearEightLargeFirstFartherBlock11Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstFartherBlock11Head0SplitS8
    (all_of_parent_slice (i := 12) (k := 2) nearEightLargeFirstFartherBlock11Head0SplitS9
    (nearEightLargeFirstFartherBlock11Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock11Head0 :
    ((squareFirstFartherHeads11.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads11.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 527497616439822516223)])
    nearEightLargeFirstFartherBlock11Head0Split

theorem nearEightLargeFirstFartherBlock11Tail :
    (squareFirstFartherHeads11.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11 :
    squareFirstFartherHeads11.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock11Head0
    (nearEightLargeFirstFartherBlock11Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
