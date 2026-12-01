import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedCompositenessBelow3166

open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 12000

private def ElevenRowCheck (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ FermatCheck Y 2 10800

private instance (e : ℕ) : Decidable (ElevenRowCheck e) := by
  unfold ElevenRowCheck FermatCheck
  infer_instance

private theorem eleven_row_2942 : ElevenRowCheck 2942 := by decide +kernel
private theorem eleven_row_2974 : ElevenRowCheck 2974 := by decide +kernel
private theorem eleven_row_3022 : ElevenRowCheck 3022 := by decide +kernel
private theorem eleven_row_3118 : ElevenRowCheck 3118 := by decide +kernel

/-- The normalized eleven seeds at the four indicated exponents have
base-two Fermat witnesses of compositeness. -/
theorem eleven_seed_composite_below_3166 {e : ℕ}
    (he : e = 2942 ∨ e = 2974 ∨ e = 3022 ∨ e = 3118) :
    let Y := (1 + (11 : ℕ) ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  have hCheck : ElevenRowCheck e := by
    rcases he with rfl | rfl | rfl | rfl
    exacts [eleven_row_2942, eleven_row_2974, eleven_row_3022, eleven_row_3118]
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hCheck.1,
    not_prime_of_fermat_check (by decide) hCheck.1 hCheck.2⟩

#print axioms eleven_seed_composite_below_3166

end OMA.Erdos1052Z11ElevenSeedCompositenessBelow3166
