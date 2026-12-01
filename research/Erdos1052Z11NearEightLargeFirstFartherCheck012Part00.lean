import Erdos1052Z11NearEightLargeFirstFartherCheck011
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

theorem nearEightLargeFirstFartherBlock21Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 498650091216252698623 ([62331255119565671263,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 498650091216252698623 ([62331255119565671263,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 498650091216252698623 ([62331255119565671263,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 498650091216252698623 ([62331255119565671263,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 383634630657928331263, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock21Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock21Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock21Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock21Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock21Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock21Head0SplitS5
    (nearEightLargeFirstFartherBlock21Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock21Head0 :
    ((squareFirstFartherHeads21.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads21.drop 0).take 1 = [(62331255119565671263, 383634630657928331263, 498650091216252698623)])
    nearEightLargeFirstFartherBlock21Head0Split

theorem nearEightLargeFirstFartherBlock21Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 0).take 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 11) nearEightLargeFirstFartherBlock21Head1SplitS0SplitT0
    (nearEightLargeFirstFartherBlock21Head1SplitS0SplitTail)

theorem nearEightLargeFirstFartherBlock21Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock21Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock21Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock21Head1SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock21Head1SplitS1SplitT1
    (nearEightLargeFirstFartherBlock21Head1SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock21Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock21Head1SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
