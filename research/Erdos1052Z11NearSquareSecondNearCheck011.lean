import Erdos1052Z11NearSquareSecondNearCheck010
import Erdos1052Z11NearSquareSecondNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareSecondNearHeads7Row1Complete :
    squareHeadCheck 57541523968855453 25364273089539473407 (117845041088275939327,1371287748987116736511,10970302006087645134847) = true := by
  decide +kernel

theorem squareSecondNearHeads7Row2Complete :
    squareHeadCheck 57541523968855453 25364273089539473407 (117845041088275939327,1371287748987116736511,17383762203182467708417) = true := by
  decide +kernel

theorem squareSecondNearHeads7Row3Complete :
    squareHeadCheck 57541523968855453 25364273089539473407 (117845041088275939327,1371287748987116736511,18505519322966204489971) = true := by
  decide +kernel

theorem squareSecondNearHeads7Row4Complete :
    squareHeadCheck 57541523968855453 25364273089539473407 (117845041088275939327,1371287748987116736511,27869410607018449829887) = true := by
  decide +kernel

theorem squareSecondNearHeads7Row5Complete :
    squareHeadCheck 57541523968855453 25364273089539473407 (117845041088275939327,1371287748987116736511,39212932150208625594367) = true := by
  decide +kernel

theorem squareSecondNearHeads7Checked :
    squareSecondNearHeads7.all (squareHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads7, List.all_cons, List.all_nil, squareSecondNearHeads7Row0Complete, squareSecondNearHeads7Row1Complete, squareSecondNearHeads7Row2Complete, squareSecondNearHeads7Row3Complete, squareSecondNearHeads7Row4Complete, squareSecondNearHeads7Row5Complete, Bool.and_self]

theorem squareSecondNearHeads8Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1534538522631621049663,4380161736887551497871])).drop 0).take 1).all (squareHeadFourthCheck 57541523968855453 25364273089539473407 (117845041088275939327,1534538522631621049663,4380161736887551497871)) = true := by
  decide +kernel

theorem squareSecondNearHeads8Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1534538522631621049663,4380161736887551497871])).drop 1).take 1).all (squareHeadFourthCheck 57541523968855453 25364273089539473407 (117845041088275939327,1534538522631621049663,4380161736887551497871)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
