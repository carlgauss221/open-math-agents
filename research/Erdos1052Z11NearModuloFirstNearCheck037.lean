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

theorem squareFirstNearHeads30Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads30Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,13479447061990845223993) = true := by
  decide +kernel

theorem squareFirstNearHeads30Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,17383762203182467708417) = true := by
  decide +kernel

theorem squareFirstNearHeads30Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstNearHeads30Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,27869410607018449829887) = true := by
  decide +kernel

theorem squareFirstNearHeads30Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,30168330516741023596543) = true := by
  decide +kernel

theorem squareFirstNearHeads30Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,39212932150208625594367) = true := by
  decide +kernel

theorem squareFirstNearHeads30Checked :
    squareFirstNearHeads30.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads30, List.all_cons, List.all_nil, squareFirstNearHeads30Row0Complete, squareFirstNearHeads30Row1Complete, squareFirstNearHeads30Row2Complete, squareFirstNearHeads30Row3Complete, squareFirstNearHeads30Row4Complete, squareFirstNearHeads30Row5Complete, squareFirstNearHeads30Row6Complete, Bool.and_self]

theorem squareFirstNearHeads31Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1534538522631621049663,4380161736887551497871])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,1534538522631621049663,4380161736887551497871)) = true := by
  decide +kernel

theorem squareFirstNearHeads31Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1534538522631621049663,4380161736887551497871])).drop 1).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,1534538522631621049663,4380161736887551497871)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
