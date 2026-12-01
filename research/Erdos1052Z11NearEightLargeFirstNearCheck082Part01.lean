import Erdos1052Z11NearEightLargeFirstNearCheck082Part00
import Erdos1052Z11NearEightLargeFirstNearCheck081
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

theorem nearEightLargeFirstNearBlock132Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock132Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 842465452428012702013 ([177917354031751407391,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock132Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 648147725985517666303, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock132Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock132Head0SplitS9
    (nearEightLargeFirstNearBlock132Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock132Head0 :
    ((squareFirstNearHeads132.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads132.drop 0).take 1 = [(177917354031751407391, 648147725985517666303, 842465452428012702013)])
    nearEightLargeFirstNearBlock132Head0Split

theorem nearEightLargeFirstNearBlock132Tail :
    (squareFirstNearHeads132.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock132 :
    squareFirstNearHeads132.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock132Head0
    (nearEightLargeFirstNearBlock132Tail)

theorem nearEightLargeFirstNearBlock133Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock133Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock133Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock133Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock133Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock133Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock133Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock133Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock133Head0SplitS0SplitT2
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock133Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock133Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock133Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock133Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
