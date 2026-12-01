import Erdos1052Z11NearEightLargeFirstNearCheck163Part00
import Erdos1052Z11NearEightLargeFirstNearCheck163Part01
import Erdos1052Z11NearEightLargeFirstNearCheck163Part02
import Erdos1052Z11NearEightLargeFirstNearCheck162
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

theorem nearEightLargeFirstNearBlock255Head4 :
    ((squareFirstNearHeads255.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255Tail :
    (squareFirstNearHeads255.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock255 :
    squareFirstNearHeads255.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock255Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock255Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock255Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock255Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock255Head4
    (nearEightLargeFirstNearBlock255Tail)))))

theorem nearEightLargeFirstNearBlock256Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 10).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 10) nearEightLargeFirstNearBlock256Head0SplitS0SplitT0
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock256Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock256Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock256Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock256Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock256Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock256Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
