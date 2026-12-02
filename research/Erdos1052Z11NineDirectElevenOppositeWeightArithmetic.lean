import Erdos1052Z11NineDirectElevenSmallBinary

namespace OMA.Erdos1052Z11NineDirectElevenOppositeWeightArithmetic

open OMA.Erdos1052Z11NineDirectElevenSmallBinary (two_direct_eleven_split_leaf_weights)
open OMA.Erdos1052Z11NineDirectElevenLowLeafArithmetic (two_direct_nonseeds_eleven_low_leaf_weights)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

/-- A large binary weight on one child is incompatible with a small
correction from the other child at the checked modulus. -/
theorem two_direct_eleven_low_second_excluded {e r s a b j k A D F cutoff kCap : ℕ}
    (hs : 0 < s) (hA : 0 < A) (hD : 0 < D)
    (hCap : A * D * F ≤ 10 ^ 508)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hGap : ((11 : ℕ) ^ e + 123) % 2 ^ cutoff +
      244 * 10 ^ 508 * 2 ^ 1709 * 11 ^ kCap < 2 ^ cutoff)
    (ha : cutoff ≤ a) (hb : b ≤ 1709) (hk : k ≤ kCap) : False := by
  let M : ℕ := 2 ^ cutoff
  let raw : ℕ := 11 ^ e + 123
  let correction : ℕ := 244 * A * s
  have hAF : A * F ≤ 10 ^ 508 := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := Nat.mul_right_comm _ _ _
    _ ≤ _ := hCap
  have hCorrection : correction ≤ 244 * 10 ^ 508 * 2 ^ 1709 * 11 ^ kCap := calc
    _ ≤ 244 * A * (s + 1) := Nat.mul_le_mul_left _ (Nat.le_succ s)
    _ = 244 * (A * F) * 2 ^ b * 11 ^ k := by rw [hS]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 244 hAF) (Nat.pow_le_pow_right Nat.zero_lt_two hb))
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hk)
  have hBelow : raw % M + correction < M :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hCorrection _) hGap
  have hPow : M ∣ r + 1 := (pow_dvd_pow 2 ha).trans
    ⟨11 ^ j * D, by rw [hR, Nat.mul_assoc]⟩
  have hEqual : 244 * A * s * (r + 1) = raw + correction := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_right_comm (244 * A) s r, hRaw]
  have hDvd : M ∣ raw + correction := hEqual ▸ hPow.mul_left (244 * A * s)
  have hCong := (Nat.mod_modEq raw M).add_right correction
  change (raw % M + correction) % M = (raw + correction) % M at hCong
  rw [Nat.mod_eq_of_lt hBelow, Nat.mod_eq_zero_of_dvd hDvd] at hCong
  have hPos : 0 < correction := Nat.mul_pos (Nat.mul_pos (by decide) hA) hs
  exact (Nat.ne_of_gt (Nat.add_pos_right _ hPos)) hCong

/-- With the checked upper binary residue gap the two terminal leaves
carry their small weights at opposite primes. -/
theorem two_direct_eleven_opposite_weights {e r s a b j k A D F : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508)
    (heLo : 13094 ≤ e) (heHi : e ≤ 96366) (he4 : e % 4 = 2)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hGap : ((11 : ℕ) ^ e + 123) % 2 ^ 5120 +
      244 * 10 ^ 508 * 2 ^ 1709 * 11 ^ 490 < 2 ^ 5120) :
    (a ≤ 1709 ∧ 490 < j ∧ 1709 < b ∧ k ≤ 490) ∨
    (b ≤ 1709 ∧ 490 < k ∧ 1709 < a ∧ j ≤ 490) := by
  obtain ⟨hBinary, hEleven, _⟩ :=
    two_direct_eleven_split_leaf_weights hr hs hA hD hF hCap heLo heHi he4 hRaw hR hS
  obtain ⟨_, hRight, hLeft⟩ :=
    two_direct_nonseeds_eleven_low_leaf_weights hr hs hA hD hF hCap heLo hRaw hR hS
  have hNoRight (hb : b ≤ 1709) (hk : k ≤ 490) : False := by
    have hMass := hRight hb hk
    exact two_direct_eleven_low_second_excluded hs hA hD hCap hRaw hR hS hGap (by omega) hb hk
  have hNoLeft (ha : a ≤ 1709) (hj : j ≤ 490) : False := by
    have hMass := hLeft ha hj
    have hSwap : 244 * A * s * r = 11 ^ e + 123 := by
      rwa [Nat.mul_right_comm (244 * A) s r]
    have hCapSwap : A * F * D ≤ 10 ^ 508 := by rwa [Nat.mul_right_comm A F D]
    exact two_direct_eleven_low_second_excluded hr hA hF hCapSwap hSwap hS hR hGap (by omega) ha hj
  rcases hBinary with ha | hb
  · have hj : 490 < j := lt_of_not_ge (hNoLeft ha)
    have hk : k ≤ 490 := hEleven.resolve_left (not_le_of_gt hj)
    have hb : 1709 < b := lt_of_not_ge (fun hBin => hNoRight hBin hk)
    exact Or.inl ⟨ha, hj, hb, hk⟩
  · have hk : 490 < k := lt_of_not_ge (hNoRight hb)
    have hj : j ≤ 490 := hEleven.resolve_right (not_le_of_gt hk)
    have ha : 1709 < a := lt_of_not_ge (fun hBin => hNoLeft hBin hj)
    exact Or.inr ⟨hb, hk, ha, hj⟩

#print axioms two_direct_eleven_low_second_excluded
#print axioms two_direct_eleven_opposite_weights

end OMA.Erdos1052Z11NineDirectElevenOppositeWeightArithmetic
