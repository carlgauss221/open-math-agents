import Erdos1052Z11NearEightLargeFirstNearCheck135Part00
import Erdos1052Z11NearEightLargeFirstNearCheck135Part01
import Erdos1052Z11NearEightLargeFirstNearCheck134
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

theorem nearEightLargeFirstNearBlock212Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock212Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock212Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock212Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock212Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 1149339649797187947661 (extendProducts ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock212Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock212Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock212Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock212Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock212Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock212Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 ([314422407899058274303,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock212Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock212Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock212Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock212Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock212Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock212Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock212Head0SplitS5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock212Head0SplitS6
    (nearEightLargeFirstNearBlock212Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock212Head0 :
    ((squareFirstNearHeads212.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads212.drop 0).take 1 = [(314422407899058274303, 342821937246779184127, 574669824898593973831)])
    nearEightLargeFirstNearBlock212Head0Split

theorem nearEightLargeFirstNearBlock212Tail :
    (squareFirstNearHeads212.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock212 :
    squareFirstNearHeads212.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock212Head0
    (nearEightLargeFirstNearBlock212Tail)

theorem nearEightLargeFirstNearBlock213Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock213Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock213Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock213Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 842465452428012702013 (extendProducts ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock213Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock213Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock213Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock213Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 ([314422407899058274303,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock213Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
