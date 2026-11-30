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

theorem squareFirstNearHeads28Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355525965987071 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1371287748987116736511,9803234355525965987071])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,9803234355525965987071)) = true := by
  decide +kernel

theorem squareFirstNearHeads28Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355525965987071 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1371287748987116736511,9803234355525965987071])).drop 1).take 2).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,1371287748987116736511,9803234355525965987071)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
