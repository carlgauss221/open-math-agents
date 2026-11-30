import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11NearExactTwelveBinarySplit

namespace OMA.Erdos1052Z11HighWeightNonseedSuppliers

open OMA.Erdos1052Z11GeneralSupplierObstructions
  (no_sophie_factor_supplier_of_relative_loss two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)

/-- A high binary weight on the successor of `r` rules out a binary seed supplier for `r`. -/
theorem high_weight_nonseed_supplier_not_binary {m r p : ℕ}
    (hm4 : m % 4 = 2) (hmLo : 5006 ≤ m) (hrPos : 0 < r)
    (hpPrime : p.Prime) (hrDvd : r ∣ p + 1)
    (hWeight : m / 4 + 6 ≤ padicValNat 2 (r + 1)) :
    ¬ p ∣ 2 ^ m + 1 := by
  let loss := m / 4 - 5
  have hLoss : loss + 5 ≤ m / 4 := by
    dsimp only [loss]
    omega
  have hPower : (2 : ℕ) ^ (m / 2 - loss) ∣ r + 1 :=
    (pow_dvd_pow 2 (show m / 2 - loss ≤ padicValNat 2 (r + 1) by
      dsimp only [loss]
      omega)).trans pow_padicValNat_dvd
  obtain ⟨X, Y, hFact, _, _, hXHi, hYHi, hXMod, hYMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega)
  intro hDvd
  rw [hFact] at hDvd
  rcases hpPrime.dvd_mul.mp hDvd with hX | hY
  · exact no_sophie_factor_supplier_of_relative_loss hLoss
      hpPrime.pos hrPos hXHi hXMod hX hPower hrDvd
  · exact no_sophie_factor_supplier_of_relative_loss hLoss
      hpPrime.pos hrPos hYHi hYMod hY hPower hrDvd

/-- Two increasing supplier links ending at `y`, whether in a chain or with both
primes dividing `y + 1`, give the same lower bound in terms of their combined weight. -/
theorem two_nonseed_suppliers_bound_eleven {r q y k : ℕ}
    (hrPrime : r.Prime) (hqPrime : q.Prime) (hr2 : r ≠ 2) (hq2 : q ≠ 2) (hrq : r ≠ q)
    (hR : ∃ z ∈ ({r, q, y} : Finset ℕ), r + 1 ≤ z ∧ r ∣ z + 1)
    (hQ : ∃ z ∈ ({r, q, y} : Finset ℕ), q + 1 ≤ z ∧ q ∣ z + 1)
    (hWeight : k + 2 < padicValNat 2 (r + 1) + padicValNat 2 (q + 1)) :
    (2 : ℕ) ^ k ≤ y := by
  obtain ⟨a, ha, hra, hrDvd⟩ := hR
  obtain ⟨b, hb, hqb, hqDvd⟩ := hQ
  have ha' : a = q ∨ a = y := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, show a ≠ r by omega, false_or] using ha
  have hb' : b = r ∨ b = y := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, show b ≠ q by omega, false_or] using hb
  rcases ha' with haEq | haEq
  · subst a
    rcases hb' with hbEq | hbEq
    · subst b
      omega
    · subst b
      exact (two_nonseed_chain_exceeds_bounds hrPrime hr2 hrDvd hqb (by omega)).le
  · subst a
    rcases hb' with hbEq | hbEq
    · subst b
      exact (two_nonseed_chain_exceeds_bounds hqPrime hq2 hqDvd hra (by omega)).le
    · subst b
      have hDvd : r * q ∣ y + 1 :=
        ((Nat.coprime_primes hrPrime hqPrime).mpr hrq).mul_dvd_of_dvd_of_dvd hrDvd hqDvd
      have hrPower : (2 : ℕ) ^ padicValNat 2 (r + 1) ≤ 2 * r :=
        (Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd).trans (by
          have := hrPrime.pos
          omega)
      have hqPower : (2 : ℕ) ^ padicValNat 2 (q + 1) ≤ 2 * q :=
        (Nat.le_of_dvd (Nat.succ_pos q) pow_padicValNat_dvd).trans (by
          have := hqPrime.pos
          omega)
      have hPower : (2 : ℕ) ^ (k + 3) ≤ 4 * (y + 1) := calc
        _ ≤ 2 ^ (padicValNat 2 (r + 1) + padicValNat 2 (q + 1)) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        _ = 2 ^ padicValNat 2 (r + 1) * 2 ^ padicValNat 2 (q + 1) := pow_add _ _ _
        _ ≤ (2 * r) * (2 * q) := Nat.mul_le_mul hrPower hqPower
        _ = (2 * 2) * (r * q) := by ac_rfl
        _ ≤ 4 * (y + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos y) hDvd)
      rw [pow_add] at hPower
      change (2 : ℕ) ^ k * 8 ≤ 4 * (y + 1) at hPower
      have hPos : 0 < (2 : ℕ) ^ k := Nat.pow_pos Nat.zero_lt_two
      omega

end OMA.Erdos1052Z11HighWeightNonseedSuppliers
