import Erdos1052Z11NearEightLargeFirstNearCheck058Part00
import Erdos1052Z11NearEightLargeFirstNearCheck058Part01
import Erdos1052Z11NearEightLargeFirstNearCheck058Part02
import Erdos1052Z11NearEightLargeFirstNearCheck057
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

theorem nearEightLargeFirstNearBlock92Head3 :
    ((squareFirstNearHeads92.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92Tail :
    (squareFirstNearHeads92.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock92 :
    squareFirstNearHeads92.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock92Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock92Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock92Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock92Head3
    (nearEightLargeFirstNearBlock92Tail))))

theorem nearEightLargeFirstNearBlock93Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock93Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock93Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock93Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock93Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock93Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock93Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock93Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 6586324892829310687651 (extendProducts ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock93Head0SplitS2SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock93Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock93Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock93Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 ([177917354031751407391,421232720687428272127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock93Head0SplitS2Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
