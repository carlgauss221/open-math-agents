import Erdos1052Z11FarMiddleBinaryCatalog
import Erdos1052Z11BinarySuccessorResidues14203
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarOneNonseedSophieResidues

open OMA.Erdos1052Z11FarMiddleBinaryCatalog (farMiddleBinaryHalfIndices)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private shift_not_dvd_of_residue_margin from Erdos1052Z11BinarySuccessorResidues14203

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 25000

private def sophiePartnerCheck (s : ℕ) : Bool :=
  decide (sophieMinus s % 11 ^ 1689 + 5 * 10 ^ 1755 < 11 ^ 1689 ∧
    sophiePlus s % 11 ^ 1689 + 5 * 10 ^ 1755 < 11 ^ 1689)

private theorem sophie_partner_catalog_checked :
    farMiddleBinaryHalfIndices.all sophiePartnerCheck = true := by
  decide +kernel

/-- Neither Sophie factor at a retained half-index is divisible by
`11 ^ 1689` after an allowed positive correction. -/
theorem far_sophie_partner_shift_not_dvd {s F d : ℕ}
    (hs : s ∈ farMiddleBinaryHalfIndices) (hSign : F = sophieMinus s ∨ F = sophiePlus s)
    (hdPos : 0 < d) (hdHi : d ≤ 5 * 10 ^ 1755) :
    ¬ (11 : ℕ) ^ 1689 ∣ F + d := by
  have hCheck := List.all_eq_true.mp sophie_partner_catalog_checked s hs
  unfold sophiePartnerCheck at hCheck
  obtain ⟨hMinus, hPlus⟩ := of_decide_eq_true hCheck
  rcases hSign with rfl | rfl
  · exact shift_not_dvd_of_residue_margin hdPos hdHi hMinus
  · exact shift_not_dvd_of_residue_margin hdPos hdHi hPlus

#print axioms far_sophie_partner_shift_not_dvd

end OMA.Erdos1052Z11FarOneNonseedSophieResidues
