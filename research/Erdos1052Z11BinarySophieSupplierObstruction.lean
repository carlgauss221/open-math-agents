import Erdos1052Z11SophieSupplierObstruction

namespace OMA.Erdos1052Z11BinarySophieSupplierObstruction

open OMA.Erdos1052Z11SophieSupplierObstruction (no_sophie_factor_supplier)

private theorem sophie_factor_size_and_residue {s F : ℕ} (hs : 2503 ≤ s)
    (hF : F = 2 ^ s + 1 - 2 ^ ((s + 1) / 2) ∨
      F = 2 ^ s + 1 + 2 ^ ((s + 1) / 2)) :
    F ≤ 2 ^ (s + 1) ∧ ∃ t : ℕ, F = 2 ^ ((s + 1) / 2) * t + 1 := by
  let b := (s + 1) / 2
  let B := (2 : ℕ) ^ b
  let Q := (2 : ℕ) ^ (s - b)
  have hb : b ≤ s - 1 := by dsimp only [b]; omega
  have hB : B ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right Nat.zero_lt_two hb
  have hCenter : (2 : ℕ) ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hCenterPos : 0 < (2 : ℕ) ^ (s - 1) := Nat.pow_pos Nat.zero_lt_two
  have hUpper : (2 : ℕ) ^ s + 1 + B ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    omega
  have hPower : (2 : ℕ) ^ s = B * Q := by
    dsimp only [B, Q]
    rw [← pow_add, show b + (s - b) = s by omega]
  have hBQ : B ≤ B * Q := Nat.le_mul_of_pos_right _ (Nat.pow_pos Nat.zero_lt_two)
  rcases hF with hF | hF
  · change F = 2 ^ s + 1 - B at hF
    refine ⟨?_, Q - 1, ?_⟩
    · rw [hF]
      exact (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans hUpper)
    · change F = B * (Q - 1) + 1
      rw [hF, hPower, Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
  · change F = 2 ^ s + 1 + B at hF
    refine ⟨hF.symm ▸ hUpper, Q + 1, ?_⟩
    change F = B * (Q + 1) + 1
    rw [hF, hPower, Nat.mul_add, Nat.mul_one]
    ac_rfl

/-- Neither Sophie Germain factor can supply a prime whose successor has the
required binary valuation. -/
theorem binary_sophie_factor_cannot_supply_successor {s r u F : ℕ}
    (hs : 2503 ≤ s) (hr : 0 < r) (hR : (2 : ℕ) ^ (2 * s - 3054) ∣ r + 1)
    (hF : F = 2 ^ s + 1 - 2 ^ ((s + 1) / 2) ∨
      F = 2 ^ s + 1 + 2 ^ ((s + 1) / 2))
    (hu : u ∣ F) : ¬ r ∣ u + 1 := by
  obtain ⟨hFHi, t, ht⟩ := sophie_factor_size_and_residue hs hF
  have hFPos : 0 < F := ht.symm ▸ Nat.succ_pos _
  have huPos : 0 < u := by
    obtain ⟨K, hK⟩ := hu
    exact Nat.pos_of_mul_pos_right (hK ▸ hFPos)
  have hMod : ∃ z : ℕ, F = 2 ^ ((2 * s) / 4) * z + 1 := by
    obtain ⟨d, hd⟩ := pow_dvd_pow 2 (by omega : (2 * s) / 4 ≤ (s + 1) / 2)
    exact ⟨d * t, by rw [ht, hd, Nat.mul_assoc]⟩
  have hHalf : (2 * s) / 2 = s := by omega
  have hFHi' : F ≤ 2 ^ ((2 * s) / 2 + 1) := by simpa only [hHalf] using hFHi
  have hWeight : (2 : ℕ) ^ ((2 * s) / 2 - 700) ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : (2 * s) / 2 - 700 ≤ 2 * s - 3054)).trans hR
  exact no_sophie_factor_supplier (m := 2 * s) (by omega) huPos hr hFHi' hMod hu hWeight

end OMA.Erdos1052Z11BinarySophieSupplierObstruction
