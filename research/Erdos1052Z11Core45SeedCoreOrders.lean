import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11UniqueSource46137211
import Mathlib.Tactic.ReduceModChar

namespace OMA.Erdos1052Z11Core45SeedCoreOrders

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

/-- A prime divisor of the full multiplicative order is forced into the seed exponent. -/
private theorem no_seed_divisor_of_order {p q a t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hqDiv : q ∣ p - 1)
    (ha : (a : ZMod p) ≠ 0)
    (hPow : (a : ZMod p) ^ ((p - 1) / q) ≠ 1) (hNo : ¬ q ∣ t) :
    ¬ p ∣ a ^ t + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hDvd
  have hZero := (ZMod.natCast_eq_zero_iff (a ^ t + 1) p).mpr hDvd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hZero
  have hPower : (a : ZMod p) ^ t = -1 := eq_neg_of_add_eq_zero_left hZero
  have hOrderTwo : orderOf (a : ZMod p) ∣ 2 * t := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hPower]
    simp
  have hOrderNo : ¬ q ∣ orderOf (a : ZMod p) := by
    intro h
    exact (hq.dvd_mul.mp (h.trans hOrderTwo)).elim hq2 hNo
  have hCoprime := (hq.coprime_iff_not_dvd.mpr hOrderNo).symm
  have hOrderMul : orderOf (a : ZMod p) ∣ q * ((p - 1) / q) := by
    rw [Nat.mul_div_cancel' hqDiv]
    exact ZMod.orderOf_dvd_card_sub_one ha
  exact hPow (orderOf_dvd_iff_pow_eq_one.mp (hCoprime.dvd_mul_left.mp hOrderMul))

private theorem five_not_dvd_eleven_seed (e : ℕ) : ¬ 5 ∣ 1 + 11 ^ e := by
  intro h
  have hZero := (ZMod.natCast_eq_zero_iff (1 + 11 ^ e) 5).mpr h
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hZero
  have hEleven : ((11 : ℕ) : ZMod 5) = 1 := by decide +kernel
  rw [hEleven, one_pow] at hZero
  exact (by decide +kernel : (1 + 1 : ZMod 5) ≠ 0) hZero

set_option maxRecDepth 12000 in
private theorem core_residue_cases :
    ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b,
      p % 4 = 3 ∨ p ∈ ({5, 61, 241, 1933, 1048573, 907039141,
                         57541523965341613, 57541523968855453} : Finset ℕ) := by
  decide +kernel

/-- The binary seed can receive only the core prime five under the given index exclusions. -/
theorem binary_core_dvd_eq_five {b p m : ℕ}
    (hb : b ∈ partners) (hpCore : p ∈ coreWith2179742219647188991 b)
    (hpPrime : p.Prime) (hmEven : m % 2 = 0) (hNo3 : ¬ 3 ∣ m) (hNo7 : ¬ 7 ∣ m)
    (hDvd : p ∣ 2 ^ m + 1) : p = 5 := by
  rcases core_residue_cases b hb p hpCore with hp3 | hpCases
  · exact (no_even_seed_of_mod_four hpPrime hp3 hmEven hDvd).elim
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpCases
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hDvd).elim
  · exact (no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hDvd).elim
  · exact (no_seed_divisor_of_order (a := 2) hpPrime (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo7 hDvd).elim
  · exact (no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hDvd).elim
  · exact (no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hDvd).elim
  · exact (no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hDvd).elim
  · exact (no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hDvd).elim

/-- The eleven seed can receive only the core prime sixty-one under the index exclusions. -/
theorem eleven_core_dvd_eq_sixtyone {b p e : ℕ}
    (hb : b ∈ partners) (hpCore : p ∈ coreWith2179742219647188991 b)
    (hpPrime : p.Prime) (heEven : e % 2 = 0)
    (hNo3 : ¬ 3 ∣ e) (hNo7 : ¬ 7 ∣ e) (hNo19 : ¬ 19 ∣ e)
    (hDvd : p ∣ 1 + 11 ^ e) : p = 61 := by
  have hd : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hDvd
  rcases core_residue_cases b hb p hpCore with hp3 | hpCases
  · exact (no_even_seed_of_mod_four hpPrime hp3 heEven hd).elim
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpCases
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (five_not_dvd_eleven_seed e hDvd).elim
  · rfl
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hd).elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo7 hd).elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hd).elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo7 hd).elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo3 hd).elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime (by decide : Nat.Prime 19)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hNo19 hd).elim

end OMA.Erdos1052Z11Core45SeedCoreOrders
