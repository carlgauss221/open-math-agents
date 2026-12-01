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

theorem nearEightLargeFirstNearBlock166Tail :
    (squareFirstNearHeads166.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock166 :
    squareFirstNearHeads166.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock166Head0
    (nearEightLargeFirstNearBlock166Tail)

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 3).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitT4 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitT5 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 6).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS0SplitT2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS0SplitT3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock167Head0SplitS0SplitT4
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeFirstNearBlock167Head0SplitS0SplitT5
    (nearEightLargeFirstNearBlock167Head0SplitS0SplitTail))))))

theorem nearEightLargeFirstNearBlock167Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock167Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
