import Erdos1052H2Z229
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source468421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem supported_eleven {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 11 ^ e) :
    c ∈ ({11} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))

private theorem modular_power {a d : ℕ} (h : d < 2 ^ 19) :
    (a : ZMod 468421) ^ d = (squarePower 468421 a 19 d : ZMod 468421) := by
  simpa only [Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff (a ^ d) (squarePower 468421 a 19 d) 468421).mpr
      (squarePower_modEq 468421 a 19 d h).symm

private theorem exact_order {a : ℕ}
    (h : squarePower 468421 a 19 468420 = 1)
    (hproper : ∀ q ∈ ({2, 3, 5, 37, 211} : Finset ℕ),
      (squarePower 468421 a 19 (468420 / q) : ZMod 468421) ≠ 1) :
    orderOf (a : ZMod 468421) = 468420 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [modular_power (by decide), h, Nat.cast_one]
  intro q hq hd
  have hmem : q ∈ Nat.primeFactors 468420 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
  have hprod : Nat.primeFactors 468420 = ({2, 3, 5, 37, 211} : Finset ℕ) := by decide +kernel
  rw [hprod] at hmem
  have hsmall : 468420 / q < 2 ^ 19 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [modular_power hsmall]
  exact hproper q hmem

private theorem order_two : orderOf (2 : ZMod 468421) = 468420 := by
  change orderOf ((2 : ℕ) : ZMod 468421) = 468420
  apply exact_order (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem order_eleven : orderOf (11 : ZMod 468421) = 468420 := by
  change orderOf ((11 : ℕ) : ZMod 468421) = 468420
  apply exact_order (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem three_dvd_index {a t : ℕ} (ha : orderOf (a : ZMod 468421) = 468420)
    (h : 468421 ∣ a ^ t + 1) : 3 ∣ t := by
  have hz := (ZMod.natCast_eq_zero_iff (a ^ t + 1) 468421).mpr h
  have hsum : (a : ZMod 468421) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hneg := eq_neg_of_add_eq_zero_left hsum
  have hs : (a : ZMod 468421) ^ (t * 2) = 1 := by
    rw [pow_mul, hneg]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hs
  rw [ha] at hd
  exact ((by decide : Nat.Prime 3).dvd_mul.mp ((by decide : 3 ∣ 468420).trans hd)).resolve_right
    (by decide)

private theorem thirteen_dvd_seed {a t : ℕ}
    (ha : a ^ 12 % 13 = 1) (hb : a ^ 6 % 13 = 12)
    (ht : t % 4 = 2) (ht3 : 3 ∣ t) : 13 ∣ a ^ t + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = 12 * j + 6 := ⟨t / 12, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, ha, hb]
  simp

private theorem prime468421 : Nat.Prime 468421 := by norm_num

/-- If 13 is absent, neither term with an exponent greater than one can supply
468421. Its sole supplier is a simple prime. -/
theorem source468421_exists_unique_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h13 : 13 ∉ P) (hq : 468421 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 468421 ∣ p + 1 := by
  obtain ⟨_, F2, F3, _, _, _, F7, _⟩ := facts hP (supported_eleven (e := e)) E
  have hb : ¬ 468421 ∣ 2 ^ m + 1 := by
    intro hd
    have h3 := three_dvd_index (a := 2) order_two hd
    exact h13 (F2 13 (by decide) (by decide) (by decide) (thirteen_dvd_seed (by decide) (by decide) hm h3))
  have hr : ¬ 468421 ∣ 1 + 11 ^ e := by
    intro hd
    have h3 := three_dvd_index (a := 11) order_eleven (by simpa only [Nat.add_comm] using hd)
    have hc := thirteen_dvd_seed (a := 11) (by decide) (by decide) he h3
    exact h13 (F7 13 (by decide) (by decide) (by decide) (by simpa only [Nat.add_comm] using hc))
  have hd : 468421 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (prime468421.dvd_mul.mp hd).resolve_left
    (fun h => (prime468421.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (prime468421.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro q hq
  exact F3 468421 prime468421 (by decide) (by decide) q hq.1 p hp hq.2 hs

end OMA.Erdos1052Z11Source468421
