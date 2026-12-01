import Erdos1052Z11NearEightLargeFirstFartherCheck005Part00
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

theorem nearEightLargeFirstFartherBlock10Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock10Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock10Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock10Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock10Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock10Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock10Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock10Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock10Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock10Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstFartherBlock10Head0SplitS6
    (nearEightLargeFirstFartherBlock10Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock10Head0 :
    ((squareFirstFartherHeads10.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads10.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 498650091216252698623)])
    nearEightLargeFirstFartherBlock10Head0Split

theorem nearEightLargeFirstFartherBlock10Tail :
    (squareFirstFartherHeads10.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock10 :
    squareFirstFartherHeads10.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock10Head0
    (nearEightLargeFirstFartherBlock10Tail)

theorem nearEightLargeFirstFartherBlock11Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock11Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock11Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock11Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock11Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock11Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock11Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 7).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock11Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock11Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock11Head0SplitS1SplitT1
    (nearEightLargeFirstFartherBlock11Head0SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock11Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock11Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
