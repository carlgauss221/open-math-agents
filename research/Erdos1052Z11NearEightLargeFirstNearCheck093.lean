import Erdos1052Z11NearEightLargeFirstNearCheck093Part00
import Erdos1052Z11NearEightLargeFirstNearCheck093Part01
import Erdos1052Z11NearEightLargeFirstNearCheck093Part02
import Erdos1052Z11NearEightLargeFirstNearCheck093Part03
import Erdos1052Z11NearEightLargeFirstNearCheck092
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

theorem nearEightLargeFirstNearBlock149Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 8).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock149Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock149Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock149Head0SplitS0SplitT2
    (all_of_parent_slice (i := 8) (k := 7) nearEightLargeFirstNearBlock149Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock149Head0SplitS0SplitTail))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
