import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadBlock17S0Hi :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,222800780807521697791,574669824898593973831])).drop 2).take 3).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 574669824898593973831 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,222800780807521697791,574669824898593973831]) s)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
