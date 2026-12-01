import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11ElevenTerminalCorrection

/-- The correction forced by the first successor's eleven power is bounded
by the normalized eleven seed and the size of the supplied prime. -/
theorem terminal_eleven_correction_bound {r y Y e j : ℕ}
    (hDvd : 11 ^ j ∣ r + 1) (hj : j ≤ e)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hyY : y ∣ Y)
    (hry : r < y) (hryDvd : r ∣ y + 1) :
    r * (11 ^ j - 1) ≤ 244 * Y := by
  obtain ⟨d, hd⟩ := hyY
  obtain ⟨k, hk⟩ := hryDvd
  let c := d * (k + 1)
  have hCorr : Y + c = d * k * (r + 1) := calc
    Y + c = d * (y + 1) + d * k := by dsimp only [c]; rw [hd]; ring
    _ = d * (r * k) + d * k := by rw [hk]
    _ = _ := by ring
  have hCap : r * c ≤ 2 * Y := calc
    r * c = d * (r * k) + d * r := by dsimp only [c]; ring
    _ = d * (y + 1) + d * r := by rw [← hk]
    _ = Y + d * (r + 1) := by rw [hd]; ring
    _ ≤ Y + d * y := Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) _
    _ = _ := by rw [hd]; ring
  have hK : 11 ^ j ∣ Y + c := by
    rw [hCorr]
    exact dvd_mul_of_dvd_right hDvd _
  have hK' : 11 ^ j ∣ 122 * (Y + c) := dvd_mul_of_dvd_right hK _
  rw [Nat.mul_add, hSeed, show 1 + 11 ^ e + 122 * c = 11 ^ e + (122 * c + 1) by omega] at hK'
  have hValue := (Nat.dvd_add_iff_right (pow_dvd_pow 11 hj)).mpr hK'
  have hC : 11 ^ j - 1 ≤ 122 * c := by
    have hLe := Nat.le_of_dvd (by omega : 0 < 122 * c + 1) hValue
    omega
  calc
    _ ≤ r * (122 * c) := Nat.mul_le_mul_left _ hC
    _ = 122 * (r * c) := by ring
    _ ≤ 122 * (2 * Y) := Nat.mul_le_mul_left 122 hCap
    _ = 244 * Y := by ring

/-- A joint modulus contradicts the correction bound once its product with
the forced eleven correction exceeds the seed. -/
theorem no_terminal_of_eleven_correction {r y Y M e j : ℕ}
    (hDvd : M ∣ r + 1) (hEleven : 11 ^ j ∣ M) (hj : j ≤ e)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hyY : y ∣ Y)
    (hry : r < y) (hryDvd : r ∣ y + 1)
    (hThreshold : 244 * Y < (M - 1) * (11 ^ j - 1)) : False := by
  have hR : M - 1 ≤ r := by
    have hLe := Nat.le_of_dvd (Nat.succ_pos r) hDvd
    omega
  exact hThreshold.not_ge ((Nat.mul_le_mul_right _ hR).trans
    (terminal_eleven_correction_bound (hEleven.trans hDvd) hj hSeed hyY hry hryDvd))

#print axioms terminal_eleven_correction_bound
#print axioms no_terminal_of_eleven_correction

end OMA.Erdos1052Z11ElevenTerminalCorrection
