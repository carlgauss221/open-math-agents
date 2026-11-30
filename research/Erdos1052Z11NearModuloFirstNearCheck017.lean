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

theorem squareFirstNearHeads10Checked :
    squareFirstNearHeads10.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads11Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 (nearPrefixProducts 57541523965341613 25364273089539473407 [111400390403704158943,4380161736887551497871,8439961874473915773151])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,8439961874473915773151)) = true := by
  decide +kernel

theorem squareFirstNearHeads11Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 4380161736887551497871 8439961874473915773151 (nearPrefixProducts 57541523965341613 25364273089539473407 [111400390403704158943,4380161736887551497871,8439961874473915773151])).drop 1).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
