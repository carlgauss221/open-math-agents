import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11SeedIndexDataBelow3778
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedCompositenessBelow3778

open OMA.Erdos1052Z11SeedIndexDataBelow3778 (elevenHalvesBelow3778)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 14000

private def ElevenRowCheck (t : ℕ) : Prop :=
  let Y := (1 + 11 ^ (2 * t)) / 122
  2 < Y ∧ FermatCheck Y 2 13200

private instance (t : ℕ) : Decidable (ElevenRowCheck t) := by
  unfold ElevenRowCheck FermatCheck
  infer_instance

private theorem eleven_row_1621 : ElevenRowCheck 1621 := by decide +kernel
private theorem eleven_row_1669 : ElevenRowCheck 1669 := by decide +kernel
private theorem eleven_row_1699 : ElevenRowCheck 1699 := by decide +kernel
private theorem eleven_row_1709 : ElevenRowCheck 1709 := by decide +kernel
private theorem eleven_row_1733 : ElevenRowCheck 1733 := by decide +kernel
private theorem eleven_row_1747 : ElevenRowCheck 1747 := by decide +kernel
private theorem eleven_row_1801 : ElevenRowCheck 1801 := by decide +kernel
private theorem eleven_row_1861 : ElevenRowCheck 1861 := by decide +kernel
private theorem eleven_row_1867 : ElevenRowCheck 1867 := by decide +kernel
private theorem eleven_row_1873 : ElevenRowCheck 1873 := by decide +kernel

/-- Each normalized seed in the window has a base-two Fermat witness of compositeness. -/
theorem eleven_seed_composite_below_3778 {t : ℕ} (ht : t ∈ elevenHalvesBelow3778) :
    let Y := (1 + (11 : ℕ) ^ (2 * t)) / 122
    1 < Y ∧ ¬ Y.Prime := by
  have hCheck : ElevenRowCheck t := by
    simp only [elevenHalvesBelow3778, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [eleven_row_1621, eleven_row_1669, eleven_row_1699, eleven_row_1709,
      eleven_row_1733, eleven_row_1747, eleven_row_1801, eleven_row_1861,
      eleven_row_1867, eleven_row_1873]
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hCheck.1,
    not_prime_of_fermat_check (by decide) hCheck.1 hCheck.2⟩

#print axioms eleven_seed_composite_below_3778

end OMA.Erdos1052Z11ElevenSeedCompositenessBelow3778
