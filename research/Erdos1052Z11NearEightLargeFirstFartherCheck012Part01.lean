import Erdos1052Z11NearEightLargeFirstFartherCheck012Part00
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

theorem nearEightLargeFirstFartherBlock21Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 383634630657928331263, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock21Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock21Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock21Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock21Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstFartherBlock21Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstFartherBlock21Head1SplitS5
    (nearEightLargeFirstFartherBlock21Head1SplitTail))))))

theorem nearEightLargeFirstFartherBlock21Head1 :
    ((squareFirstFartherHeads21.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads21.drop 1).take 1 = [(62331255119565671263, 383634630657928331263, 527497616439822516223)])
    nearEightLargeFirstFartherBlock21Head1Split

theorem nearEightLargeFirstFartherBlock21Tail :
    (squareFirstFartherHeads21.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock21 :
    squareFirstFartherHeads21.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock21Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock21Head1
    (nearEightLargeFirstFartherBlock21Tail))

theorem nearEightLargeFirstFartherBlock22Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 10) nearEightLargeFirstFartherBlock22Head0SplitS0SplitT0
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock22Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock22Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock22Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock22Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
