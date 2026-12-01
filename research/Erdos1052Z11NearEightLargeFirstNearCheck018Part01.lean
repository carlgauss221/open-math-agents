import Erdos1052Z11NearEightLargeFirstNearCheck018Part00
import Erdos1052Z11NearEightLargeFirstNearCheck017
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

theorem nearEightLargeFirstNearBlock29Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock29Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock29Head0SplitS3SplitT1
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock29Head0SplitS3SplitT2
    (nearEightLargeFirstNearBlock29Head0SplitS3SplitTail)))

theorem nearEightLargeFirstNearBlock29Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock29Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock29Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1371287748987116736511, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock29Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock29Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock29Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock29Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock29Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock29Head0SplitS5
    (nearEightLargeFirstNearBlock29Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock29Head0 :
    ((squareFirstNearHeads29.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads29.drop 0).take 1 = [(117845041088275939327, 1371287748987116736511, 9803234355530954362111)])
    nearEightLargeFirstNearBlock29Head0Split

theorem nearEightLargeFirstNearBlock29Tail :
    (squareFirstNearHeads29.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29 :
    squareFirstNearHeads29.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock29Head0
    (nearEightLargeFirstNearBlock29Tail)

theorem nearEightLargeFirstNearBlock30Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 13479447061990845223993 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 13479447061990845223993 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock30Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 13479447061990845223993 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 13479447061990845223993 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
