import Erdos1052Z11SoleBinarySourceObstruction

namespace OMA.Erdos1052Z11SophieSupplierObstruction

set_option exponentiation.threshold 1600
set_option maxRecDepth 6000

private theorem no_sophie_factor_supplier_of_loss {m r p F loss : ℕ}
    (hLoss : loss ≤ 735) (hm : 5006 ≤ m) (hp : 0 < p) (hr : 0 < r)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : ∃ z : ℕ, F = 2 ^ (m / 4) * z + 1)
    (hPF : p ∣ F) (hWeight : 2 ^ (m / 2 - loss) ∣ r + 1) :
    ¬ r ∣ p + 1 := by
  obtain ⟨z, hMod⟩ := hMod
  have hFPos : 0 < F := hMod ▸ Nat.succ_pos _
  obtain ⟨d, hD⟩ := hPF
  have hdPos : 0 < d := Nat.pos_of_ne_zero fun hd =>
    hFPos.ne' (by simpa only [hd, Nat.mul_zero] using hD)
  have hdF : d ≤ F := by
    rw [hD, Nat.mul_comm p d]
    exact Nat.le_mul_of_pos_right d hp
  rintro ⟨c, hC⟩
  have hcPos : 0 < c := Nat.pos_of_ne_zero fun hc =>
    Nat.succ_ne_zero p (by simpa only [hc, Nat.mul_zero] using hC)
  have hrLower : 2 ^ (m / 2 - loss) ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hWeight
  have hrDouble : 2 ^ (m / 2 - loss) ≤ 2 * r := hrLower.trans (by omega)
  have hProd : d * c * r = F + d := calc
    _ = d * (r * c) := by ac_rfl
    _ = d * (p + 1) := by rw [← hC]
    _ = F + d := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d p, ← hD]
  have hUpper : 2 * (F + d) ≤ 2 ^ (m / 2 + 3) := calc
    _ ≤ 2 * (2 ^ (m / 2 + 1) + 2 ^ (m / 2 + 1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hF (hdF.trans hF))
    _ = 2 ^ (m / 2 + 3) := by
      rw [show (2 : ℕ) ^ (m / 2 + 3) = 2 ^ (m / 2 + 1) * 4 by
        rw [show m / 2 + 3 = m / 2 + 1 + 2 by omega, pow_add]
        rfl]
      omega
  have hDC : d * c ≤ 2 ^ 738 := by
    refine le_of_mul_le_mul_right (a := (2 : ℕ) ^ (m / 2 - loss)) ?_
      (Nat.pow_pos (by decide))
    calc
      _ ≤ (d * c) * (2 * r) := Nat.mul_le_mul_left _ hrDouble
      _ = 2 * (F + d) := by rw [← hProd]; ac_rfl
      _ ≤ 2 ^ (m / 2 + 3) := hUpper
      _ ≤ (2 : ℕ) ^ 738 * 2 ^ (m / 2 - loss) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hExpanded : d * c * (r + 1) = 2 ^ (m / 4) * z + (1 + d + d * c) := by
    rw [Nat.mul_add, Nat.mul_one, hProd, hMod]
    ac_rfl
  have hSmallPow : 2 ^ (m / 4) ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : m / 4 ≤ m / 2 - loss)).trans hWeight
  have hResidue : 2 ^ (m / 4) ∣ 1 + d + d * c := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right (2 ^ (m / 4)) z)).mpr
    rw [← hExpanded]
    exact hSmallPow.mul_left (d * c)
  have hResidueLt : 1 + d + d * c < 2 ^ (m / 4) := calc
    _ ≤ 1 + 2 ^ 738 + 2 ^ 738 :=
      Nat.add_le_add (Nat.add_le_add_left ((Nat.le_mul_of_pos_right d hcPos).trans hDC) 1) hDC
    _ < 2 ^ 740 := by decide +kernel
    _ ≤ 2 ^ (m / 4) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact hResidueLt.not_ge (Nat.le_of_dvd (by omega) hResidue)

/-- A divisor of a Sophie Germain factor cannot supply a prime whose successor
has enough binary valuation. -/
theorem no_sophie_factor_supplier {m r p F : ℕ}
    (hm : 5006 ≤ m) (hp : 0 < p) (hr : 0 < r)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : ∃ z : ℕ, F = 2 ^ (m / 4) * z + 1)
    (hPF : p ∣ F) (hWeight : 2 ^ (m / 2 - 700) ∣ r + 1) :
    ¬ r ∣ p + 1 :=
  no_sophie_factor_supplier_of_loss (loss := 700) (by decide) hm hp hr hF hMod hPF hWeight

/-- The Sophie Germain supplier obstruction with a loss of 735. -/
theorem no_sophie_factor_supplier_735 {m r p F : ℕ}
    (hm : 5006 ≤ m) (hp : 0 < p) (hr : 0 < r)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : ∃ z : ℕ, F = 2 ^ (m / 4) * z + 1)
    (hPF : p ∣ F) (hWeight : 2 ^ (m / 2 - 735) ∣ r + 1) :
    ¬ r ∣ p + 1 :=
  no_sophie_factor_supplier_of_loss (loss := 735) (by decide) hm hp hr hF hMod hPF hWeight

end OMA.Erdos1052Z11SophieSupplierObstruction
