import Erdos1052Z11NearEightLargeFirstNearCheck148Part00
import Erdos1052Z11NearEightLargeFirstNearCheck148Part01
import Erdos1052Z11NearEightLargeFirstNearCheck148Part02
import Erdos1052Z11NearEightLargeFirstNearCheck148Part03
import Erdos1052Z11NearEightLargeFirstNearCheck147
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

theorem nearEightLargeFirstNearBlock233Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock233Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock233Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock233Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock233Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock233Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock233Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock233Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([342821937246779184127,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock233Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock233Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock233Head0SplitS5SplitTail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
