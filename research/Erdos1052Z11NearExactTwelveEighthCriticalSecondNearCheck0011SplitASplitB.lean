import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0011SplitASplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0010
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock25OK :
    secondNearHeadBlock25.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock25, List.all_cons, List.all_nil, secondNearHeadBlock25Complete, Bool.and_self]

theorem secondNearHeadBlock26S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1684930904856882839551,6586324892829310687651])).drop 0).take 3).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1684930904856882839551,6586324892829310687651]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
