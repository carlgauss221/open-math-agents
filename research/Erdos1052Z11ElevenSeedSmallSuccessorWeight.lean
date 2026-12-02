import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11ElevenSeedSmallSuccessorWeight

/-- The smaller of the two eleven successor weights is bounded by the
normalized small cofactor. -/
theorem one_eleven_successor_weight_le {e a y z s : ℕ}
    (he : a + 1 ≤ e) (hPos : 0 < s) (hBound : 122 * s - 1 < 11 ^ (a + 1))
    (hSeed : 122 * (y * z * s) = 1 + 11 ^ e) :
    padicValNat 11 (y + 1) ≤ a ∨ padicValNat 11 (z + 1) ≤ a := by
  by_contra! hLarge
  let d : ℕ := 11 ^ (a + 1)
  have hyDvd : d ∣ y + 1 :=
    (pow_dvd_pow 11 (Nat.succ_le_of_lt hLarge.1)).trans pow_padicValNat_dvd
  have hzDvd : d ∣ z + 1 :=
    (pow_dvd_pow 11 (Nat.succ_le_of_lt hLarge.2)).trans pow_padicValNat_dvd
  have hyZero := Nat.modEq_zero_iff_dvd.mpr hyDvd
  have hzZero := Nat.modEq_zero_iff_dvd.mpr hzDvd
  have hShift : (y + 1) * (z + 1) ≡ (y + 1) + (z + 1) [MOD d] :=
    (hyZero.mul hzZero).trans (hyZero.add hzZero).symm
  have hExpanded : y * z + ((y + 1) + (z + 1)) ≡ 1 + ((y + 1) + (z + 1)) [MOD d] := by
    convert hShift.add_right 1 using 1 <;> ring
  have hOne : y * z ≡ 1 [MOD d] := hExpanded.add_right_cancel' _
  have hProduct : y * z * s ≡ s [MOD d] := by
    simpa only [one_mul] using hOne.mul_right s
  have hNormalized : 122 * (y * z * s) ≡ 1 [MOD d] := by
    rw [hSeed]
    have hEleven : d ∣ 11 ^ e := pow_dvd_pow 11 he
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hEleven).add_left 1
  have hReduced : 1 ≡ 122 * s [MOD d] := hNormalized.symm.trans (hProduct.mul_left 122)
  have hDvd : d ∣ 122 * s - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 122 * s)).mp hReduced
  exact hBound.not_ge (Nat.le_of_dvd (by omega) hDvd)

#print axioms one_eleven_successor_weight_le

end OMA.Erdos1052Z11ElevenSeedSmallSuccessorWeight
