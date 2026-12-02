import Erdos1052Z11NineThreeBinaryOldSophieKeyDataPart0
import Erdos1052Z11NineThreeBinaryOldSophieKeyDataPart1
import Erdos1052Z11NineThreeBinaryOldSophieKeyDataPart2

namespace OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys

set_option Elab.async false
set_option maxRecDepth 18000

private def oldKeyBlock : SophieKeyBlock 2503 106836 :=
  (oldKeysGroup0.append oldKeysGroup1).append oldKeysGroup2

/-- The keys covered by the checked single-sign Sophie witnesses. -/
def oldSophieWitnessKeys : List ℕ := oldKeyBlock.keys

theorem old_sophie_witness_key_case {s : ℕ} (hLo : 2503 ≤ s) (hHi : s ≤ 106835)
    (hPrime : s.Prime) (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    SophieKeyCase oldSophieWitnessKeys s :=
  oldKeyBlock.covered hHi hLo (by omega) hPrime hMod

#print axioms old_sophie_witness_key_case

end OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys
