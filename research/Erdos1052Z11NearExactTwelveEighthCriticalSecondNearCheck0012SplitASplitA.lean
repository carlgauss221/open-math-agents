import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock29S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1729323243444820508671,3011361496229313396223])).drop 0).take 1).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [117845041088275939327,1729323243444820508671,3011361496229313396223]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
