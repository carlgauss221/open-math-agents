import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock27OK :
    secondFartherHeadBlock27.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem secondFartherHeadBlock28S0 :
    (((criticalFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,383634630657928331263,487300670404803166207])).drop 0).take 2).all (fun s => criticalAtFourth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 s (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,383634630657928331263,487300670404803166207]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
