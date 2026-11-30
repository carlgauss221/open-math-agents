import Mathlib.Algebra.Order.Ring.Nat

namespace OMA.Erdos1052Z11NearElevenSupplier2012

set_option maxRecDepth 15000 in
set_option exponentiation.threshold 5318 in
/-- A supplier in the eleven seed, together with the joint successor bound,
forces the eleven exponent below 2012. -/
theorem near_eleven_seed_supplier_lt_2012 {m e y d r : ℕ}
    (hm : 5700 ≤ m) (hr : 0 < r) (hd : 0 < d) (hdCap : d ≤ 10 ^ 853)
    (hy : 1 + 11 ^ e = 122 * y * d)
    (hJoint : 2 ^ (m - 382) * 11 ^ (e - 932) ≤ (r + 1) * (2 ^ 12 * 10 ^ 872))
    (hEleven : (11 : ℕ) ^ (e - 1773) ∣ r + 1) (hSource : r ∣ y + 1) :
    e < 2012 := by
  by_contra! he
  obtain ⟨l, hl⟩ := hSource
  have hlPos : 0 < l := Nat.pos_of_ne_zero fun hlZero =>
    Nat.succ_ne_zero y (by simpa only [hlZero, Nat.mul_zero] using hl)
  let J := (2 : ℕ) ^ 12 * 10 ^ 872
  have hJPos : 0 < J :=
    Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos (by decide))
  have hNumeric : J * 2 * 11 ^ 694 ≤ (2 : ℕ) ^ 5318 := by
    dsimp only [J]
    decide +kernel
  have hTwiceScaled : 2 * (11 : ℕ) ^ (e - 238) * J ≤ (r + 1) * J := calc
    _ = (J * 2 * 11 ^ 694) * 11 ^ (e - 932) := by
      rw [show e - 238 = 694 + (e - 932) by omega, pow_add]
      ac_rfl
    _ ≤ 2 ^ (m - 382) * 11 ^ (e - 932) :=
      Nat.mul_le_mul_right _ (hNumeric.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    _ ≤ (r + 1) * J := hJoint
  have hTwice : 2 * (11 : ℕ) ^ (e - 238) ≤ r + 1 :=
    Nat.le_of_mul_le_mul_right hTwiceScaled hJPos
  have hrLo : (11 : ℕ) ^ (e - 238) ≤ r :=
    Nat.le_of_mul_le_mul_left (hTwice.trans (by omega : r + 1 ≤ 2 * r)) Nat.zero_lt_two
  let K := 122 * d
  have hKPos : 0 < K := Nat.mul_pos (by decide) hd
  have hKSmall : K + 1 < (11 : ℕ) ^ 2012 :=
    (Nat.succ_le_succ (Nat.mul_le_mul_left 122 hdCap)).trans_lt (by decide +kernel)
  have hKE : K + 1 < (11 : ℕ) ^ e :=
    hKSmall.trans_le (Nat.pow_le_pow_right (by decide) he)
  have hEqK : K * y = 1 + 11 ^ e := calc
    _ = 122 * y * d := by dsimp only [K]; ac_rfl
    _ = _ := hy.symm
  have hProduct : K * l * r = 11 ^ e + (K + 1) := calc
    _ = K * (r * l) := by ac_rfl
    _ = K * (y + 1) := by rw [← hl]
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hEqK]; ac_rfl
  have hKL : K * l < 2 * (11 : ℕ) ^ 238 := by
    apply Nat.lt_of_mul_lt_mul_right (a := (11 : ℕ) ^ (e - 238))
    calc
      _ ≤ K * l * r := Nat.mul_le_mul_left _ hrLo
      _ = 11 ^ e + (K + 1) := hProduct
      _ < 2 * 11 ^ e := by omega
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, show 238 + (e - 238) = e by omega]
  have hExpanded : K * l * (r + 1) = 11 ^ e + (K * l + K + 1) := by
    rw [Nat.mul_add, Nat.mul_one, hProduct]
    ac_rfl
  have hPowDiv : (11 : ℕ) ^ (e - 1773) ∣ 11 ^ e := pow_dvd_pow 11 (Nat.sub_le _ _)
  have hResidueDiv : (11 : ℕ) ^ (e - 1773) ∣ K * l + K + 1 := by
    apply (Nat.dvd_add_iff_right hPowDiv).mpr
    rw [← hExpanded]
    exact hEleven.mul_left (K * l)
  have hKLe : K ≤ K * l := Nat.le_mul_of_pos_right K hlPos
  have hResidueLt : K * l + K + 1 < (11 : ℕ) ^ (e - 1773) := calc
    _ ≤ K * l + K * l + 1 := Nat.add_le_add_right (Nat.add_le_add_left hKLe _) _
    _ < 4 * (11 : ℕ) ^ 238 + 1 := by omega
    _ < (11 : ℕ) ^ 239 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hResiduePos : 0 < K * l + K + 1 :=
    hKPos.trans_le ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  exact hResidueLt.not_ge (Nat.le_of_dvd hResiduePos hResidueDiv)

end OMA.Erdos1052Z11NearElevenSupplier2012
