import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11TwoStepSophieLowerThreshold

set_option exponentiation.threshold 1600
set_option maxRecDepth 6000

/-- A divisor of the bounded Sophie Germain factor cannot reach the terminal
prime through two successive divisibility steps at this binary weight.
The congruence needs only `m / 4 ≥ 1326` and `m / 2 - 1320 ≥ m / 4`,
both of which follow from `m ≥ 5304`. -/
theorem no_two_step_sophie_supplier_at_5304 {m p q r F : ℕ}
    (hm : 5304 ≤ m) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : ∃ z : ℕ, F = 2 ^ (m / 4) * z + 1)
    (hpF : p ∣ F) (hqDvd : q ∣ p + 1) (hWeight : 2 ^ (m / 2 - 1320) ∣ r + 1) :
    ¬ r ∣ q + 1 := by
  obtain ⟨z, hMod⟩ := hMod
  obtain ⟨K, hK⟩ := hpF
  obtain ⟨c, hC⟩ := hqDvd
  rintro ⟨l, hL⟩
  let D := K * c * l
  let w := m / 2 - 1320
  have hcPos : 0 < c := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, Nat.mul_zero] using hC)
  have hlPos : 0 < l := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero q (by simpa only [hZero, Nat.mul_zero] using hL)
  have hKBound : K ≤ F := by
    rw [hK]
    exact Nat.le_mul_of_pos_left K hp
  have hStep : K * c * q = F + K := calc
    _ = K * (q * c) := by rw [Nat.mul_assoc K c q, Nat.mul_comm c q]
    _ = K * (p + 1) := by rw [← hC]
    _ = F + K := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K p, ← hK]
  have hKC : K * c ≤ F + K := by
    rw [← hStep]
    exact Nat.le_mul_of_pos_right (K * c) hq
  have hChain : D * r = F + K + K * c := calc
    _ = (K * c) * (r * l) := by
      dsimp only [D]
      rw [Nat.mul_assoc (K * c) l r, Nat.mul_comm l r]
    _ = (K * c) * (q + 1) := by rw [← hL]
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hStep]
  have hChainBound : D * r ≤ 4 * F := by
    rw [hChain]
    omega
  have hWeightSize : 2 ^ w ≤ 2 * r :=
    Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos r) hWeight) (by omega)
  have hExponent : 3 + (m / 2 + 1) = w + 1324 := by
    dsimp only [w]
    omega
  have hBound : (2 : ℕ) ^ w * D ≤ 2 ^ w * 2 ^ 1324 := calc
    _ ≤ (2 * r) * D := Nat.mul_le_mul_right D hWeightSize
    _ = 2 * (D * r) := by rw [Nat.mul_assoc 2 r D, Nat.mul_comm r D]
    _ ≤ 2 * (4 * F) := Nat.mul_le_mul_left 2 hChainBound
    _ = 8 * F := (Nat.mul_assoc 2 4 F).symm
    _ ≤ 8 * 2 ^ (m / 2 + 1) := Nat.mul_le_mul_left 8 hF
    _ = _ := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add 2 3, ← Nat.pow_add 2 w, hExponent]
  have hDCap : D ≤ 2 ^ 1324 :=
    Nat.le_of_mul_le_mul_left hBound (Nat.pow_pos Nat.zero_lt_two)
  have hKCLeD : K * c ≤ D := Nat.le_mul_of_pos_right _ hlPos
  have hKLeD : K ≤ D := Nat.le_trans (Nat.le_mul_of_pos_right K hcPos) hKCLeD
  have hExpansion : D * (r + 1) = 2 ^ (m / 4) * z + (1 + K + K * c + D) := by
    simp only [Nat.mul_add, Nat.mul_one, hChain, hMod, Nat.add_assoc]
  have hShortWeight : 2 ^ (m / 4) ∣ r + 1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by dsimp only [w]; omega : m / 4 ≤ w)) hWeight
  have hResidue : 2 ^ (m / 4) ∣ 1 + K + K * c + D := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (2 ^ (m / 4)) z)).mpr
    rw [← hExpansion]
    exact Nat.dvd_mul_left_of_dvd hShortWeight D
  have hResidueLt : 1 + K + K * c + D < 2 ^ (m / 4) := calc
    _ ≤ 1 + 2 ^ 1324 + 2 ^ 1324 + 2 ^ 1324 := by
      have hKCap := Nat.le_trans hKLeD hDCap
      have hKCCap := Nat.le_trans hKCLeD hDCap
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hKCap 1) hKCCap) hDCap
    _ < 2 ^ 1326 := by decide +kernel
    _ ≤ 2 ^ (m / 4) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact (Nat.not_le_of_lt hResidueLt) (Nat.le_of_dvd (by omega) hResidue)

#print axioms no_two_step_sophie_supplier_at_5304

end OMA.Erdos1052Z11TwoStepSophieLowerThreshold
