import Erdos1052Z11OddPartBoundsAt2362
import Erdos1052Z11TerminalOddPartTight

namespace OMA.Erdos1052Z11TerminalTightOddDataAt2362

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11TerminalOddPartTight (terminal_odd_part_le_tight)

def tightOddPartLimit2362 (w : ℕ) : ℕ :=
  (151 * elevenSeed2362 / (100 * (2 ^ w - elevenSeed2362 % 2 ^ w)) + 1) / 2 ^ w

/-- The positive odd part of a successor with an eleven-seed supplier
satisfies the bound from the normalized seed's residue. -/
theorem eleven_terminal_tight_odd_part_data_at_2362 {r y : ℕ}
    (hr : 76 ≤ r) (hry : r < y) (hrDiv : r ∣ y + 1) (hySeed : y ∣ elevenSeed2362)
    (hResidue : 0 < elevenSeed2362 % 2 ^ padicValNat 2 (r + 1)) :
    let w := padicValNat 2 (r + 1)
    ∃ q, r + 1 = 2 ^ w * q ∧ 0 < q ∧ q ≤ tightOddPartLimit2362 w := by
  let w := padicValNat 2 (r + 1)
  obtain ⟨q, hPow⟩ : (2 : ℕ) ^ w ∣ r + 1 := pow_padicValNat_dvd
  have hqPos : 0 < q := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero r (by simpa only [hZero, mul_zero] using hPow)
  obtain ⟨k, hkEq⟩ := hrDiv
  obtain ⟨d, hd⟩ := hySeed
  have hk : 2 ≤ k := by
    by_contra! hSmall
    have hKr : r * k ≤ r := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show k ≤ 1 by omega)
    omega
  refine ⟨q, hPow, hqPos, ?_⟩
  exact terminal_odd_part_le_tight (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hr hk
    (by simpa only [Nat.mul_comm] using hkEq) hd hPow hResidue

#print axioms eleven_terminal_tight_odd_part_data_at_2362

end OMA.Erdos1052Z11TerminalTightOddDataAt2362
