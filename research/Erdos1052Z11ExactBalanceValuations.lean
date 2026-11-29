import Erdos1052Z11RequiredExponents
import Erdos1052Z11UniqueSource46137211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactBalanceValuations

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

private theorem factorization_prod_eq_zero {P : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (hP : ∀ p ∈ P, p.Prime) (hNo : q ∉ P) : (∏ p ∈ P, p).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  obtain ⟨p, hp, hqd⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p)).mp h
  exact hNo ((Nat.prime_dvd_prime_iff_eq hq (hP p hp)).mp hqd ▸ hp)

private theorem no_dvd_pow_add_one {a t : ℕ} (ha : 1 < a) (ht : 0 < t) :
    ¬ a ∣ a ^ t + 1 := by
  have hPow : a ∣ a ^ t := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ]
    exact dvd_mul_left _ _
  intro h
  rw [Nat.add_comm] at h
  have hOne : a ∣ 1 := by
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h hPow
  exact (not_le_of_gt ha) (Nat.le_of_dvd (by decide) hOne)

private theorem eleven_seed_factorization_two {e : ℕ} (he : e % 2 = 0) :
    (1 + 11 ^ e).factorization 2 = 1 := by
  have hPow : (11 ^ e : ℕ) % 4 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
    rw [pow_mul, Nat.pow_mod, show (11 ^ 2 : ℕ) % 4 = 1 by decide, one_pow]
    decide
  have hMod : (1 + 11 ^ e : ℕ) % 4 = 2 := by
    rw [Nat.add_mod, hPow]
  have hEven : 2 ∣ 1 + 11 ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd (1 + 11 ^ e) (by decide : 2 ∣ 4), hMod]
  have hNoFour : ¬ 2 ^ 2 ∣ 1 + 11 ^ e := by
    intro h
    have hZero : (1 + 11 ^ e : ℕ) % 4 = 0 := Nat.mod_eq_zero_of_dvd h
    exact (by decide : (2 : ℕ) ≠ 0) (hMod.symm.trans hZero)
  have hn : (1 + 11 ^ e : ℕ) ≠ 0 := by positivity
  have hLo := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp hEven
  have hHi := Nat.lt_of_not_ge (fun h => hNoFour ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h))
  exact Nat.le_antisymm (Nat.le_of_lt_succ hHi) hLo

/-- The two exponent valuations are supplied exactly by the successors of the simple primes. -/
theorem exact_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) :
    (∏ p ∈ P, (p + 1)).factorization 2 = m ∧
    (∏ p ∈ P, (p + 1)).factorization 11 = e := by
  have h11Prime : Nat.Prime 11 := by decide
  have h11 : 11 ∉ P := fun h =>
    (by decide : (11 : ℕ) ≠ 5) ((setup5 hP h11Prime (by decide) E hm4).2.2.2 11 h (by decide))
  have h2 : 2 ∉ P := fun h => (hP 2 h).2 rfl
  have hmPos : 0 < m := by omega
  have hePos : 0 < e := by omega
  have hmEven : m % 2 = 0 := by omega
  have heEven : e % 2 = 0 := by omega
  have hProdFactors (q : ℕ) (hq : q.Prime) (hNo : q ∉ P) :
      (∏ p ∈ P, p).factorization q = 0 :=
    factorization_prod_eq_zero hq (fun p hp => (hP p hp).1) hNo
  have hLeftProd : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hRightProd : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hEquation (q : ℕ) :
      (2 ^ m + 1).factorization q + (1 + 11 ^ e).factorization q + (∏ p ∈ P, (p + 1)).factorization q =
      (2 ^ (m + 1)).factorization q + (11 ^ e).factorization q + (∏ p ∈ P, p).factorization q := by
    have hVal := congrArg (fun n : ℕ => n.factorization q) E
    change ((2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1)).factorization q =
      (2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p).factorization q at hVal
    rw [Nat.factorization_mul (by positivity) hLeftProd,
        Nat.factorization_mul (by positivity : (2 ^ m + 1 : ℕ) ≠ 0) (by positivity),
        Nat.factorization_mul (by positivity) hRightProd,
        Nat.factorization_mul (by positivity : (2 ^ (m + 1) : ℕ) ≠ 0) (by positivity)] at hVal
    simpa only [Finsupp.add_apply] using hVal
  have hBinTwo : (2 ^ m + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (no_dvd_pow_add_one (by decide) hmPos)
  have hBinEleven : (2 ^ m + 1).factorization 11 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (no_even_seed_of_mod_four h11Prime (by decide) hmEven)
  have hSeedEleven : (1 + 11 ^ e).factorization 11 = 0 := by
    rw [Nat.add_comm]
    exact Nat.factorization_eq_zero_of_not_dvd (no_dvd_pow_add_one (by decide) hePos)
  have hEqTwo := hEquation 2
  have hEqEleven := hEquation 11
  simp only [hBinTwo, eleven_seed_factorization_two heEven, hProdFactors 2 Nat.prime_two h2,
    Nat.prime_two.factorization_pow, h11Prime.factorization_pow, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 11), Nat.add_zero, Nat.zero_add] at hEqTwo
  simp only [hBinEleven, hSeedEleven, hProdFactors 11 h11Prime h11,
    Nat.prime_two.factorization_pow, h11Prime.factorization_pow, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (11 : ℕ) ≠ 2), Nat.add_zero, Nat.zero_add] at hEqEleven
  exact ⟨by omega, hEqEleven⟩

/-- Subtracting any prescribed core gives the two residues of the remaining product. -/
theorem outside_residues_of_balance {m e : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : C ⊆ P) :
    (∏ p ∈ P \ C, (p + 1)).factorization 2 % 4 =
      (6 - (∏ p ∈ C, (p + 1)).factorization 2 % 4) % 4 ∧
    (∏ p ∈ P \ C, (p + 1)).factorization 11 % 4 =
      (6 - (∏ p ∈ C, (p + 1)).factorization 11 % 4) % 4 := by
  have hProdNonzero (S : Finset ℕ) : (∏ p ∈ S, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hSplit (q : ℕ) :
      (∏ p ∈ P, (p + 1)).factorization q =
        (∏ p ∈ P \ C, (p + 1)).factorization q + (∏ p ∈ C, (p + 1)).factorization q := by
    rw [← Finset.prod_sdiff (f := fun p => p + 1) hCore,
      Nat.factorization_mul (hProdNonzero _) (hProdNonzero _), Finsupp.add_apply]
  obtain ⟨h2, h11⟩ := exact_of_balance hP E hm4 he4
  rw [hSplit] at h2 h11
  exact ⟨by omega, by omega⟩

end OMA.Erdos1052Z11ExactBalanceValuations
