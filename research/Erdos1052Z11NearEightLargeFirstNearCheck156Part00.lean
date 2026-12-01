import Erdos1052Z11NearEightLargeFirstNearCheck155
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

theorem nearEightLargeFirstNearBlock243Head7 :
    ((squareFirstNearHeads243.drop 13).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Tail :
    (squareFirstNearHeads243.drop 19).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243 :
    squareFirstNearHeads243.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock243Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock243Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock243Head2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock243Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock243Head4
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock243Head5
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock243Head6
    (all_of_parent_slice (i := 13) (k := 6) nearEightLargeFirstNearBlock243Head7
    (nearEightLargeFirstNearBlock243Tail))))))))

theorem nearEightLargeFirstNearBlock244Head0 :
    ((squareFirstNearHeads244.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 648147725985517666303 842465452428012702013 ([342821937246779184127,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock244Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 648147725985517666303, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock244Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock244Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock244Head1SplitS2
    (nearEightLargeFirstNearBlock244Head1SplitTail)))

theorem nearEightLargeFirstNearBlock244Head1 :
    ((squareFirstNearHeads244.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads244.drop 1).take 1 = [(342821937246779184127, 648147725985517666303, 842465452428012702013)])
    nearEightLargeFirstNearBlock244Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
