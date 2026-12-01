import Erdos1052Z11NearEightLargeFirstNearCheck054Part00
import Erdos1052Z11NearEightLargeFirstNearCheck054Part01
import Erdos1052Z11NearEightLargeFirstNearCheck053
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

theorem nearEightLargeFirstNearBlock86Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1197513616878056488663 ([177917354031751407391,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1197513616878056488663 ([177917354031751407391,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock86Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1197513616878056488663 ([177917354031751407391,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1197513616878056488663 ([177917354031751407391,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock86Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock86Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock86Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock86Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock86Head0SplitS3
    (nearEightLargeFirstNearBlock86Head0SplitTail))))

theorem nearEightLargeFirstNearBlock86Head0 :
    ((squareFirstNearHeads86.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads86.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 1197513616878056488663)])
    nearEightLargeFirstNearBlock86Head0Split

theorem nearEightLargeFirstNearBlock86Tail :
    (squareFirstNearHeads86.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock86 :
    squareFirstNearHeads86.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock86Head0
    (nearEightLargeFirstNearBlock86Tail)

theorem nearEightLargeFirstNearBlock87Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock87Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock87Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock87Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2190080839788595206463 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock87Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock87Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock87Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock87Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock87Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock87Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock87Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 2450808588881491496767 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
