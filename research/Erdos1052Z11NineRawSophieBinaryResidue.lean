import Erdos1052Z11NestedSophieDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineRawSophieBinaryResidue

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open private sophie_shift_le from Erdos1052Z11NestedSophieDivisibility

/-- Both raw Sophie blocks are one modulo every positive binary power
at most their middle power. -/
theorem raw_sophie_binary_residue {u b : ℕ} (hb : 0 < b) (hu : b ≤ (u + 1) / 2)
    (sign : Bool) : (if sign then sophiePlus u else sophieMinus u) % 2 ^ b = 1 := by
  let M : ℕ := 2 ^ b
  have hTop : (2 : ℕ) ^ u ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
  have hMiddle : (2 : ℕ) ^ ((u + 1) / 2) ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hu)
  have hBase : (2 : ℕ) ^ u + 1 ≡ 1 [MOD M] := by
    simpa only [Nat.zero_add] using hTop.add_right 1
  have hOne : 1 % M = 1 := Nat.mod_eq_of_lt
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hb.ne')
  cases sign
  · change sophieMinus u % M = 1
    have hSum : sophieMinus u + 2 ^ ((u + 1) / 2) = (2 : ℕ) ^ u + 1 :=
      Nat.sub_add_cancel (sophie_shift_le u)
    have hShifted : sophieMinus u + 2 ^ ((u + 1) / 2) ≡
        1 + 2 ^ ((u + 1) / 2) [MOD M] := by
      rw [hSum]
      exact hBase.trans (by simpa only [Nat.add_zero] using hMiddle.symm.add_left 1)
    have hResidue : sophieMinus u % M = 1 % M := Nat.ModEq.add_right_cancel' _ hShifted
    exact hResidue.trans hOne
  · change sophiePlus u % M = 1
    have hCong : sophiePlus u ≡ 1 [MOD M] := by
      simpa only [sophiePlus, Nat.add_zero] using hBase.add hMiddle
    exact (show sophiePlus u % M = 1 % M from hCong).trans hOne

#print axioms raw_sophie_binary_residue

end OMA.Erdos1052Z11NineRawSophieBinaryResidue
