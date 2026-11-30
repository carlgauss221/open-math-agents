import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherCheck0002SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherCheck0001
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadBlock7OK :
    firstFartherHeadBlock7.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [firstFartherHeadBlock7, List.all_cons, List.all_nil, firstFartherHeadBlock7Complete, Bool.and_self]

theorem firstFartherHeadBlock8S0 :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 942757631008264484863 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,177917354031751407391,942757631008264484863])).drop 0).take 4).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 942757631008264484863 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,177917354031751407391,942757631008264484863]) s)) = true := by
  decide +kernel

theorem firstFartherHeadBlock8S1 :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 942757631008264484863 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,177917354031751407391,942757631008264484863])).drop 4).take 4).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 62331255119565671263 177917354031751407391 942757631008264484863 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,177917354031751407391,942757631008264484863]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
