import Erdos1052Z11NearEightLargeFirstFartherCheck008Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck007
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

theorem nearEightLargeFirstFartherBlock16Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 314422407899058274303, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock16Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock16Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock16Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock16Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock16Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock16Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock16Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstFartherBlock16Head0SplitS7
    (nearEightLargeFirstFartherBlock16Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock16Head0 :
    ((squareFirstFartherHeads16.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads16.drop 0).take 1 = [(62331255119565671263, 314422407899058274303, 487300670404803166207)])
    nearEightLargeFirstFartherBlock16Head0Split

theorem nearEightLargeFirstFartherBlock16Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 498650091216252698623 ([62331255119565671263,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 314422407899058274303, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock16Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock16Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock16Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock16Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstFartherBlock16Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstFartherBlock16Head1SplitS5
    (nearEightLargeFirstFartherBlock16Head1SplitTail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
