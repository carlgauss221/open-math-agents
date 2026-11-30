import Mathlib.Algebra.Order.Ring.Nat

namespace OMA.Erdos1052Z11ElevenSeedSupplierObstruction

set_option exponentiation.threshold 1952 in
/-- The lower bound and eleven-adic weight of the successor exclude an
eleven seed divisor with a small cofactor as its supplier. -/
theorem eleven_seed_cannot_supply_large_successor {e c d r : ℕ}
    (he : 2764 ≤ e) (hr : 0 < r) (hd : 0 < d) (hdHi : d ≤ 10 ^ 806)
    (hEq : 1 + 11 ^ e = 122 * c * d)
    (hLarge : (2 : ℕ) ^ 1952 * 11 ^ (e - 1663) ≤ r + 1)
    (hVal : (11 : ℕ) ^ (e - 1663) ∣ r + 1) :
    ¬ r ∣ c + 1 := by
  rintro ⟨l, hl⟩
  let K := 122 * d
  have hKPos : 0 < K := Nat.mul_pos (by decide) hd
  have hKSmall : K + 1 < (11 : ℕ) ^ 777 :=
    (Nat.succ_le_succ (Nat.mul_le_mul_left 122 hdHi)).trans_lt (by decide +kernel)
  have hKE : K + 1 < (11 : ℕ) ^ e :=
    hKSmall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hTwice : 2 * (11 : ℕ) ^ (e - 1100) ≤ r + 1 := calc
    _ = (2 * (11 : ℕ) ^ 563) * 11 ^ (e - 1663) := by
      rw [Nat.mul_assoc, ← pow_add, show 563 + (e - 1663) = e - 1100 by omega]
    _ ≤ (2 : ℕ) ^ 1952 * 11 ^ (e - 1663) := Nat.mul_le_mul_right _ (by decide +kernel)
    _ ≤ r + 1 := hLarge
  have hrLo : (11 : ℕ) ^ (e - 1100) ≤ r :=
    Nat.le_of_mul_le_mul_left (hTwice.trans (by omega : r + 1 ≤ 2 * r)) Nat.zero_lt_two
  have hEqK : K * c = 1 + 11 ^ e := calc
    _ = 122 * c * d := by dsimp only [K]; ac_rfl
    _ = _ := hEq.symm
  have hProduct : K * l * r = 11 ^ e + (K + 1) := calc
    _ = K * (r * l) := by ac_rfl
    _ = K * (c + 1) := by rw [← hl]
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hEqK]; ac_rfl
  have hKL : K * l < 2 * (11 : ℕ) ^ 1100 := by
    apply Nat.lt_of_mul_lt_mul_right (a := (11 : ℕ) ^ (e - 1100))
    calc
      _ ≤ K * l * r := Nat.mul_le_mul_left _ hrLo
      _ = 11 ^ e + (K + 1) := hProduct
      _ < 2 * 11 ^ e := by omega
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, show 1100 + (e - 1100) = e by omega]
  have hExpanded : K * l * (r + 1) = 11 ^ e + (K * l + K + 1) := by
    rw [Nat.mul_add, Nat.mul_one, hProduct]
    ac_rfl
  have hPowDiv : (11 : ℕ) ^ (e - 1663) ∣ 11 ^ e := pow_dvd_pow 11 (Nat.sub_le _ _)
  have hResidueDiv : (11 : ℕ) ^ (e - 1663) ∣ K * l + K + 1 := by
    apply (Nat.dvd_add_iff_right hPowDiv).mpr
    rw [← hExpanded]
    exact hVal.mul_left (K * l)
  have hResidueLt : K * l + K + 1 < (11 : ℕ) ^ (e - 1663) := calc
    _ = K * l + (K + 1) := Nat.add_assoc _ _ _
    _ < 2 * (11 : ℕ) ^ 1100 + 11 ^ 777 := Nat.add_lt_add hKL hKSmall
    _ ≤ (11 : ℕ) ^ 1101 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hResiduePos : 0 < K * l + K + 1 :=
    hKPos.trans_le ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  exact hResidueLt.not_ge (Nat.le_of_dvd hResiduePos hResidueDiv)

end OMA.Erdos1052Z11ElevenSeedSupplierObstruction
