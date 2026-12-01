import Erdos1052Z11FarSophieResidueChecks
import Erdos1052Z11BinarySuccessorResidues14203
import Erdos1052Z11AtLeastTwoLargeNonseeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBinarySuccessorResidues52109

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11FarSophieResidueWindow (far_sophie_residue_margins)
open private raw_sophie_blocks_ge from Erdos1052Z11AtLeastTwoLargeNonseeds
open private shift_not_dvd_of_residue_margin from Erdos1052Z11BinarySuccessorResidues14203

set_option exponentiation.threshold 3000

private theorem raw_sophie_shift_not_dvd_52109 {s F z : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hsHi : s < 52109)
    (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hz : 0 < z) (hzHi : z ≤ 5 * 10 ^ 68) : ¬ (11 : ℕ) ^ 70 ∣ F + z := by
  have hMargins := far_sophie_residue_margins hsOdd hsLo hsHi
  have hRes : F % (11 : ℕ) ^ 70 + 5 * 10 ^ 68 < 11 ^ 70 := by
    rcases hF with rfl | rfl
    · exact hMargins.1
    · exact hMargins.2
  exact shift_not_dvd_of_residue_margin hz hzHi hRes

/-- A Sophie factor with a small cofactor bounds the eleven-adic valuation
of the corresponding successor. -/
theorem raw_sophie_block_successor_weight_le_69_52109 {s F d x p : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hsHi : s < 52109)
    (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hFactor : F = d * x * p) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ 10 ^ 68) : padicValNat 11 (p + 1) ≤ 69 := by
  by_contra! hBig
  have hDvd : (11 : ℕ) ^ 70 ∣ p + 1 :=
    (pow_dvd_pow 11 (show 70 ≤ padicValNat 11 (p + 1) by omega)).trans pow_padicValNat_dvd
  have hAdd : F + d * x = d * x * (p + 1) := by
    rw [hFactor, Nat.mul_add, Nat.mul_one]
  exact raw_sophie_shift_not_dvd_52109 hsOdd hsLo hsHi hF (Nat.mul_pos hd hx)
    (Nat.mul_le_mul hdHi hxHi) (hAdd ▸ hDvd.trans (dvd_mul_left _ _))

/-- A large prime in a Sophie factor cannot have its successor bounded only
by the core and small exteriors after the small factor is included. -/
theorem raw_sophie_block_successor_obstruction_scaled_52109 {s F d x u j : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hsHi : s < 52109)
    (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hFactor : F = d * x * u) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ 10 ^ 68)
    (hjDvd : 11 ^ j ∣ u + 1) (hjBound : x * (u + 1) ≤ 2 * 11 ^ j * 10 ^ 478) :
    False := by
  have hBlock : (2 : ℕ) ^ (s - 1) ≤ F := by
    obtain ⟨hMinus, hPlus⟩ := raw_sophie_blocks_ge (by omega : 3 ≤ s)
    rcases hF with rfl | rfl <;> assumption
  have hLo : 5 * (2 * (11 : ℕ) ^ 69 * 10 ^ 478) < F :=
    ((by decide +kernel : 5 * (2 * (11 : ℕ) ^ 69 * 10 ^ 478) < 2 ^ 2502).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))).trans_le hBlock
  have hAdd : F + d * x = d * x * (u + 1) := by
    rw [hFactor, Nat.mul_add, Nat.mul_one]
  have hj : 70 ≤ j := by
    by_contra! hShort
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega : j ≤ 69)
    apply hLo.not_ge
    calc
      F ≤ F + d * x := Nat.le_add_right _ _
      _ = d * (x * (u + 1)) := hAdd.trans (Nat.mul_assoc _ _ _)
      _ ≤ 5 * (2 * 11 ^ 69 * 10 ^ 478) := Nat.mul_le_mul hdHi (hjBound.trans
        (Nat.mul_le_mul_right (10 ^ 478) (Nat.mul_le_mul_left 2 hPow)))
  have hDiv : (11 : ℕ) ^ 70 ∣ F + d * x := by
    rw [hAdd]
    exact ((pow_dvd_pow 11 hj).trans hjDvd).trans (dvd_mul_left _ _)
  exact raw_sophie_shift_not_dvd_52109 hsOdd hsLo hsHi hF
    (Nat.mul_pos hd hx) (Nat.mul_le_mul hdHi hxHi) hDiv

#print axioms raw_sophie_block_successor_weight_le_69_52109
#print axioms raw_sophie_block_successor_obstruction_scaled_52109

end OMA.Erdos1052Z11FarBinarySuccessorResidues52109
