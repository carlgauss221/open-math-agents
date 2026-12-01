import Erdos1052Z11NearEightLargeFirstFartherCheck012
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

theorem nearEightLargeFirstFartherBlock22Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head4SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock22Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock22Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock22Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock22Head4SplitS3
    (nearEightLargeFirstFartherBlock22Head4SplitTail))))

theorem nearEightLargeFirstFartherBlock22Head4 :
    ((squareFirstFartherHeads22.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads22.drop 9).take 1 = [(62331255119565671263, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstFartherBlock22Head4Split

theorem nearEightLargeFirstFartherBlock22Tail :
    (squareFirstFartherHeads22.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22 :
    squareFirstFartherHeads22.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock22Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock22Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock22Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock22Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock22Head4
    (nearEightLargeFirstFartherBlock22Tail)))))

theorem nearEightLargeFirstFartherBlock23Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock23Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
