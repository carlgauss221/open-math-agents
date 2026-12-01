import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedCompositenessBelow3242

open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 12000

private def ElevenRowCheck (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ FermatCheck Y 2 11200

private instance (e : ℕ) : Decidable (ElevenRowCheck e) := by
  unfold ElevenRowCheck FermatCheck
  infer_instance

private theorem eleven_row_3166 : ElevenRowCheck 3166 := by decide +kernel
private theorem eleven_row_3194 : ElevenRowCheck 3194 := by decide +kernel
private theorem eleven_row_3202 : ElevenRowCheck 3202 := by decide +kernel
private theorem eleven_row_3214 : ElevenRowCheck 3214 := by decide +kernel
private theorem eleven_row_3226 : ElevenRowCheck 3226 := by decide +kernel

/-- The normalized eleven seeds at the four indicated exponents have
base-two Fermat witnesses of compositeness. -/
theorem eleven_seed_composite_below_3242 {e : ℕ}
    (he : e = 3166 ∨ e = 3194 ∨ e = 3202 ∨ e = 3214 ∨ e = 3226) :
    let Y := (1 + (11 : ℕ) ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  have hCheck : ElevenRowCheck e := by
    rcases he with rfl | rfl | rfl | rfl | rfl
    exacts [eleven_row_3166, eleven_row_3194, eleven_row_3202, eleven_row_3214, eleven_row_3226]
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hCheck.1,
    not_prime_of_fermat_check (by decide) hCheck.1 hCheck.2⟩

#print axioms eleven_seed_composite_below_3242

end OMA.Erdos1052Z11ElevenSeedCompositenessBelow3242
