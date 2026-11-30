import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0004SplitASplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0003
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock13OK :
    secondFartherHeadBlock13.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [secondFartherHeadBlock13, List.all_cons, List.all_nil, secondFartherHeadBlock13Complete, Bool.and_self]

theorem secondFartherHeadBlock14OK :
    secondFartherHeadBlock14.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem secondFartherHeadBlock15S0 :
    (((criticalFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,222800780807521697791,648147725985517666303])).drop 0).take 4).all (fun s => criticalAtFourth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 648147725985517666303 s (extendProducts (nearPrefixProducts 57541523968855453 40509232342592651263 [62331255119565671263,222800780807521697791,648147725985517666303]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
