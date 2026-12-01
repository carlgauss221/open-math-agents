import Erdos1052Z11NearEightLargeFirstNearCheck137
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

theorem nearEightLargeFirstNearBlock216Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1371287748987116736511 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock216Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock216Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock216Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock216Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock216Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock216Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock216Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock216Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock216Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock216Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock216Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock216Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 ([314422407899058274303,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock216Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstNearBlock216Head0SplitS7
    (nearEightLargeFirstNearBlock216Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock216Head0 :
    ((squareFirstNearHeads216.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads216.drop 0).take 1 = [(314422407899058274303, 383634630657928331263, 487300670404803166207)])
    nearEightLargeFirstNearBlock216Head0Split

theorem nearEightLargeFirstNearBlock216Tail :
    (squareFirstNearHeads216.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock216 :
    squareFirstNearHeads216.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock216Head0
    (nearEightLargeFirstNearBlock216Tail)

theorem nearEightLargeFirstNearBlock217Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock217Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
