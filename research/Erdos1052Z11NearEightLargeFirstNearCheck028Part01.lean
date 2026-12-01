import Erdos1052Z11NearEightLargeFirstNearCheck028Part00
import Erdos1052Z11NearEightLargeFirstNearCheck027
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

theorem nearEightLargeFirstNearBlock44Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock44Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock44Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock44Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock44Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock44Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock44Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1684930904856882839551, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock44Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock44Head0SplitS8
    (nearEightLargeFirstNearBlock44Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock44Head0 :
    ((squareFirstNearHeads44.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads44.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 4633559988187553595391)])
    nearEightLargeFirstNearBlock44Head0Split

theorem nearEightLargeFirstNearBlock44Tail :
    (squareFirstNearHeads44.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock44 :
    squareFirstNearHeads44.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock44Head0
    (nearEightLargeFirstNearBlock44Tail)

theorem nearEightLargeFirstNearBlock45Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
