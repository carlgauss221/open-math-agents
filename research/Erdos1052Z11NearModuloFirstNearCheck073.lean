import Erdos1052Z11NearModuloFirstNearCheck072
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads61Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,2190080839788595206463,3011361496229313396223])).drop 3).take 9).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,3011361496229313396223)) = true := by
  decide +kernel

theorem squareFirstNearHeads61Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,3011361496229313396223) = true := by
  unfold thresholdHeadCheck
  change ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,2190080839788595206463,3011361496229313396223])).drop 0).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,3011361496229313396223)) = true
  refine all_of_parent_slice squareFirstNearHeads61Row0Fourth0 ?_
  change ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,2190080839788595206463,3011361496229313396223])).drop 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,3011361496229313396223)) = true
  refine all_of_parent_slice squareFirstNearHeads61Row0Fourth1 ?_
  change ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,2190080839788595206463,3011361496229313396223])).drop 12).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,3011361496229313396223)) = true
  decide +kernel

theorem squareFirstNearHeads61Checked :
    squareFirstNearHeads61.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads61, List.all_cons, List.all_nil, squareFirstNearHeads61Row0Complete, Bool.and_self]

theorem squareFirstNearHeads62Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,4633559988187553595391) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,8439961874473915773151) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,9803234355525965987071) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,9803234355530954362111) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,10884592478940280645777) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,17383762203182467708417) = true := by
  decide +kernel

theorem squareFirstNearHeads62Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,2190080839788595206463,17520646718308761651703) = true := by
  decide +kernel

theorem squareFirstNearHeads62Checked :
    squareFirstNearHeads62.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads62, List.all_cons, List.all_nil, squareFirstNearHeads62Row0Complete, squareFirstNearHeads62Row1Complete, squareFirstNearHeads62Row2Complete, squareFirstNearHeads62Row3Complete, squareFirstNearHeads62Row4Complete, squareFirstNearHeads62Row5Complete, squareFirstNearHeads62Row6Complete, squareFirstNearHeads62Row7Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
