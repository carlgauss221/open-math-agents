import Erdos1052Z11NearEightLargeFirstNearCheck130Part00
import Erdos1052Z11NearEightLargeFirstNearCheck130Part01
import Erdos1052Z11NearEightLargeFirstNearCheck130Part02
import Erdos1052Z11NearEightLargeFirstNearCheck129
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

theorem nearEightLargeFirstNearBlock203Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock203Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock203Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock203Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock203Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock203Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock203Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 648147725985517666303, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock203Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock203Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock203Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock203Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock203Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock203Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstNearBlock203Head0SplitS6
    (nearEightLargeFirstNearBlock203Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock203Head0 :
    ((squareFirstNearHeads203.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads203.drop 0).take 1 = [(222800780807521697791, 648147725985517666303, 921302829984080986111)])
    nearEightLargeFirstNearBlock203Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
