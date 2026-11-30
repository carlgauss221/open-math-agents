import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadBlock26OK :
    firstFartherHeadBlock26.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem firstFartherHeadBlock27OK :
    firstFartherHeadBlock27.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem firstFartherHeadBlock28OK :
    firstFartherHeadBlock28.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem firstFartherHeadBlock29S0 :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,342821937246779184127,383634630657928331263])).drop 0).take 3).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,342821937246779184127,383634630657928331263]) s)) = true := by
  decide +kernel

theorem firstFartherHeadBlock29S1 :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,342821937246779184127,383634630657928331263])).drop 3).take 3).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,342821937246779184127,383634630657928331263]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
