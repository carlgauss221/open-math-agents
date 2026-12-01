import Erdos1052Z11NearEightLargeFirstFartherCheck012Part03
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

theorem nearEightLargeFirstFartherBlock22Head4SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head4SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 8).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head4SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head4SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 527497616439822516223 (extendProducts ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstFartherBlock22Head4SplitS0SplitT0
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstFartherBlock22Head4SplitS0SplitT1
    (nearEightLargeFirstFartherBlock22Head4SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock22Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock22Head4SplitS0Split)

theorem nearEightLargeFirstFartherBlock22Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 487300670404803166207 498650091216252698623 ([62331255119565671263,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
