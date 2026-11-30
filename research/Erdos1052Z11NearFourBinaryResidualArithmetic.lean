import Erdos1052Z11ExactSixSeedSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourBinaryResidual

open private failsFermat not_prime_of_failed_fermat from Erdos1052Z11ExactSixSeedSieve

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

/-- The binary exponents and gcds which occur in the compatible near-core pairs. -/
def nearFourResidualData : Finset (ℕ × ℕ) :=
  {(418, 5), (422, 5), (434, 5), (438, 5), (446, 5), (450, 305), (454, 5),
    (462, 5), (470, 5), (478, 5)}

private theorem checked_fermat :
    ∀ md ∈ nearFourResidualData,
      let R := (2 ^ md.1 + 1) / md.2
      3 < R ∧ R - 1 < 2 ^ 590 ∧ (failsFermat R 2 ∨ failsFermat R 3) := by
  decide +kernel

/-- Each of the distinct binary quotients is nontrivial and composite. -/
theorem near_four_residue_composite_of_data {m g : ℕ} (hm : (m, g) ∈ nearFourResidualData) :
    1 < (2 ^ m + 1) / g ∧ ¬ ((2 ^ m + 1) / g).Prime := by
  obtain ⟨hR, hBits, hFail⟩ := checked_fermat (m, g) hm
  refine ⟨(by decide : (1 : ℕ) < 3).trans hR, ?_⟩
  rcases hFail with hTwo | hThree
  · exact not_prime_of_failed_fermat (by decide) ((by decide : (2 : ℕ) < 3).trans hR) hBits hTwo
  · exact not_prime_of_failed_fermat (by decide) hR hBits hThree

end OMA.Erdos1052Z11NearFourBinaryResidual
