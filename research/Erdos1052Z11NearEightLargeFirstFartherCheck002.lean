import Erdos1052Z11NearEightLargeFirstFartherCheck002Part03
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

theorem nearEightLargeFirstFartherBlock5Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock5Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 1371287748987116736511 ([62331255119565671263,177917354031751407391,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock5Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 177917354031751407391, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock5Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock5Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock5Head1SplitS2
    (nearEightLargeFirstFartherBlock5Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock5Head1 :
    ((squareFirstFartherHeads5.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads5.drop 1).take 1 = [(62331255119565671263, 177917354031751407391, 1371287748987116736511)])
    nearEightLargeFirstFartherBlock5Head1Split

theorem nearEightLargeFirstFartherBlock5Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 1534538522631621049663 ([62331255119565671263,177917354031751407391,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 1534538522631621049663 ([62331255119565671263,177917354031751407391,1534538522631621049663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
