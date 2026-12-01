import Erdos1052Z11NearEightLargeFirstNearCheck111Part00
import Erdos1052Z11NearEightLargeFirstNearCheck110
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

theorem nearEightLargeFirstNearBlock172Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock172Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock172Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock172Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock172Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock172Head0SplitS4
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock172Head0SplitS5
    (nearEightLargeFirstNearBlock172Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock172Head0 :
    ((squareFirstNearHeads172.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads172.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 1197513616878056488663)])
    nearEightLargeFirstNearBlock172Head0Split

theorem nearEightLargeFirstNearBlock172Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
