import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11GeneralSupplierObstructions

/-- The relative binary weight excludes a supplier from the specified Sophie factor. -/
theorem no_sophie_factor_supplier_of_relative_loss {m r p F loss : ℕ}
    (hLoss : loss + 5 ≤ m / 4) (hp : 0 < p) (hr : 0 < r)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : ∃ z : ℕ, F = 2 ^ (m / 4) * z + 1)
    (hPF : p ∣ F) (hWeight : 2 ^ (m / 2 - loss) ∣ r + 1) :
    ¬ r ∣ p + 1 := by
  obtain ⟨z, hMod⟩ := hMod
  obtain ⟨d, hD⟩ := hPF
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
  have hDC : d * c ≤ 2 ^ (loss + 3) := by
    refine Nat.le_of_mul_le_mul_right (c := (2 : ℕ) ^ (m / 2 - loss)) ?_
      (Nat.pow_pos (by decide))
    calc
      _ ≤ (d * c) * (2 * r) := Nat.mul_le_mul_left _ hrDouble
      _ = 2 * (F + d) := by rw [← hProd]; ac_rfl
      _ ≤ 2 ^ (m / 2 + 3) := hUpper
      _ = (2 : ℕ) ^ (loss + 3) * 2 ^ (m / 2 - loss) := by
        rw [← pow_add, show loss + 3 + (m / 2 - loss) = m / 2 + 3 by omega]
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
    _ ≤ 1 + 2 ^ (loss + 3) + 2 ^ (loss + 3) :=
      Nat.add_le_add (Nat.add_le_add_left ((Nat.le_mul_of_pos_right d hcPos).trans hDC) 1) hDC
    _ < 2 ^ (loss + 5) := by
      have hFour : (2 : ℕ) ^ (loss + 5) = 2 ^ (loss + 3) * 4 := by
        rw [show loss + 5 = loss + 3 + 2 by omega, pow_add]
        rfl
      rw [hFour]
      have hPowerPos : 0 < (2 : ℕ) ^ (loss + 3) := Nat.pow_pos Nat.zero_lt_two
      omega
    _ ≤ 2 ^ (m / 4) := Nat.pow_le_pow_right Nat.zero_lt_two hLoss
  exact hResidueLt.not_ge (Nat.le_of_dvd (by omega) hResidue)

/-- The successor chain forces its last supplier above a bound from the two weights. -/
theorem two_nonseed_chain_exceeds_bounds {r s p k : ℕ}
    (hrPrime : r.Prime) (hr2 : r ≠ 2) (hrS : r ∣ s + 1) (hSP : s + 1 ≤ p)
    (hBounds : k + 1 < padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) :
    2 ^ k < p := by
  let a := padicValNat 2 (r + 1)
  let b := padicValNat 2 (s + 1)
  have ha : (2 : ℕ) ^ a ∣ r + 1 := pow_padicValNat_dvd
  have hb : (2 : ℕ) ^ b ∣ s + 1 := pow_padicValNat_dvd
  have hCoprime : r.Coprime ((2 : ℕ) ^ b) :=
    Nat.Coprime.pow_right b ((Nat.coprime_primes hrPrime Nat.prime_two).mpr hr2)
  have hDiv : r * 2 ^ b ∣ s + 1 := hCoprime.mul_dvd_of_dvd_of_dvd hrS hb
  have hLEr : (2 : ℕ) ^ a ≤ 2 * r := (Nat.le_of_dvd (Nat.succ_pos r) ha).trans
    (by have hr := hrPrime.pos; omega)
  have hUpper : (2 : ℕ) ^ (a + b) ≤ 2 * p := calc
    _ = 2 ^ a * 2 ^ b := pow_add _ _ _
    _ ≤ (2 * r) * 2 ^ b := Nat.mul_le_mul_right _ hLEr
    _ = 2 * (r * 2 ^ b) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (s + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos s) hDiv)
    _ ≤ _ := Nat.mul_le_mul_left _ hSP
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  calc
    2 * (2 : ℕ) ^ k = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
    _ < 2 ^ (a + b) := Nat.pow_lt_pow_right (by decide) hBounds
    _ ≤ 2 * p := hUpper

end OMA.Erdos1052Z11GeneralSupplierObstructions
