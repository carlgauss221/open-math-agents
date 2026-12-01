import Erdos1052Z11NearEightLargeFirstNearCheck106Part00
import Erdos1052Z11NearEightLargeFirstNearCheck106Part01
import Erdos1052Z11NearEightLargeFirstNearCheck106Part02
import Erdos1052Z11NearEightLargeFirstNearCheck106Part03
import Erdos1052Z11NearEightLargeFirstNearCheck105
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

theorem nearEightLargeFirstNearBlock167Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS4SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock167Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock167Head0SplitS4SplitT1
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock167Head0SplitS4SplitT2
    (nearEightLargeFirstNearBlock167Head0SplitS4SplitTail)))

theorem nearEightLargeFirstNearBlock167Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock167Head0SplitS4Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
