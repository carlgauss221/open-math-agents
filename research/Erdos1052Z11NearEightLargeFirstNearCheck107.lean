import Erdos1052Z11NearEightLargeFirstNearCheck107Part00
import Erdos1052Z11NearEightLargeFirstNearCheck107Part01
import Erdos1052Z11NearEightLargeFirstNearCheck107Part02
import Erdos1052Z11NearEightLargeFirstNearCheck107Part03
import Erdos1052Z11NearEightLargeFirstNearCheck106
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

theorem nearEightLargeFirstNearBlock168Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitS2SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock168Head0SplitS2SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock168Head0SplitS2SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock168Head0SplitS2SplitT2
    (nearEightLargeFirstNearBlock168Head0SplitS2SplitTail)))

theorem nearEightLargeFirstNearBlock168Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock168Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock168Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
