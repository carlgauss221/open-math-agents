import Erdos1052Z11NearEightLargeFirstFartherCheck002Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck001
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock4Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 921302829984080986111 ([62331255119565671263,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 177917354031751407391, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock4Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstFartherBlock4Head0SplitS7
    (nearEightLargeFirstFartherBlock4Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock4Head0 :
    ((squareFirstFartherHeads4.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads4.drop 0).take 1 = [(62331255119565671263, 177917354031751407391, 921302829984080986111)])
    nearEightLargeFirstFartherBlock4Head0Split

theorem nearEightLargeFirstFartherBlock4Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 1371287748987116736511 (extendProducts ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock4Head1SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock4Head1SplitS1SplitT1
    (nearEightLargeFirstFartherBlock4Head1SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock4Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock4Head1SplitS1Split)

theorem nearEightLargeFirstFartherBlock4Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock4Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 935394667426513682431 ([62331255119565671263,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
