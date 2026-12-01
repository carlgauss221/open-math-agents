import Erdos1052Z11NearEightLargeFirstNearCheck064Part00
import Erdos1052Z11NearEightLargeFirstNearCheck064Part01
import Erdos1052Z11NearEightLargeFirstNearCheck064Part02
import Erdos1052Z11NearEightLargeFirstNearCheck064Part03
import Erdos1052Z11NearEightLargeFirstNearCheck063
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock105Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 842465452428012702013 ([177917354031751407391,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 842465452428012702013 ([177917354031751407391,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock105Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock105Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock105Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock105Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock105Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock105Head0SplitS4
    (nearEightLargeFirstNearBlock105Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock105Head0 :
    ((squareFirstNearHeads105.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads105.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 842465452428012702013)])
    nearEightLargeFirstNearBlock105Head0Split

theorem nearEightLargeFirstNearBlock105Tail :
    (squareFirstNearHeads105.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock105 :
    squareFirstNearHeads105.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock105Head0
    (nearEightLargeFirstNearBlock105Tail)

theorem nearEightLargeFirstNearBlock106Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock106Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
