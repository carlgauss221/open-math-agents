import Erdos1052Z11AllSmallThreePresent
import Erdos1052Z11UniqueSource16381
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RequiredExponents

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private thirteen_dvd_seed from Erdos1052Z11UniqueSource16381

def core : Finset ℕ :=
  insert 466567 (insert 468421 (insert 524287 OMA.Erdos1052Z11AllSmallThreePresent.core))

/-- A balance transfers divisibility of the product of successors to lower bounds
on the two exponents. The odd seed contributes one additional factor of two. -/
theorem valuation_lower_bounds_of_balance {m e a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h11 : 11 ∉ P)
    (htwo : 2 ^ a ∣ ∏ p ∈ P, (p + 1))
    (heleven : 11 ^ b ∣ ∏ p ∈ P, (p + 1)) : a ≤ m ∧ b ≤ e := by
  have heven : 2 ∣ 1 + 11 ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have htwo' : 2 ^ (a + 1) ∣ 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p := by
    rw [← E]
    simpa [Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      ((mul_dvd_mul heven htwo).mul_left (2 ^ m + 1))
  have heleven' : 11 ^ b ∣ 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p := by
    rw [← E]
    exact heleven.mul_left _
  have hnz : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hval {q k : ℕ} (hq : q.Prime) (hnot : q ∉ P)
      (hdiv : q ^ k ∣ 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
      k ≤ (2 ^ (m + 1)).factorization q + (11 ^ e).factorization q := by
    have hprod : (∏ p ∈ P, p).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p)).mp h
      exact hnot ((Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp ▸ hp)
    have hbig := (hq.pow_dvd_iff_le_factorization
      (mul_ne_zero (by positivity) hnz)).mp hdiv
    rw [Nat.factorization_mul (by positivity) hnz,
      Nat.factorization_mul (by positivity) (by positivity)] at hbig
    simpa only [Finsupp.add_apply, hprod, Nat.add_zero] using hbig
  have hprime11 : Nat.Prime 11 := by decide
  have hm := hval Nat.prime_two (fun h => (hP 2 h).2 rfl) htwo'
  have he := hval hprime11 h11 heleven'
  simp only [Nat.prime_two.factorization_pow, hprime11.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 11),
    Nat.add_zero] at hm
  simp only [Nat.prime_two.factorization_pow, hprime11.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (11 : ℕ) ≠ 2),
    Nat.zero_add] at he
  exact ⟨by omega, he⟩

private theorem core_two_dvd : 2 ^ 101 ∣ ∏ p ∈ core, (p + 1) := by
  norm_num [core, OMA.Erdos1052Z11AllSmallThreePresent.core, Finset.prod_insert, Finset.prod_singleton]

private theorem core_eleven_dvd : 11 ^ 15 ∣ ∏ p ∈ core, (p + 1) := by
  norm_num [core, OMA.Erdos1052Z11AllSmallThreePresent.core, Finset.prod_insert, Finset.prod_singleton]

/-- The 23 required primes imply lower bounds on both seed exponents. -/
theorem exponent_bounds_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : core ⊆ P) : 106 ≤ m ∧ 22 ≤ e := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3⟩ := setup5 hP (by decide) (by decide) E hm4
  have h11 : 11 ∉ P := fun hp => (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hmodm : ¬ 3 ∣ m := fun hd =>
    h13 (F2 13 (by decide) (by decide) (by decide)
      (thirteen_dvd_seed (by decide) (by decide) hm4 hd))
  have hmode : ¬ 3 ∣ e := fun hd =>
    h13 (F7 13 (by decide) (by decide) (by decide) (by
      simpa only [Nat.add_comm] using
        (thirteen_dvd_seed (a := 11) (by decide) (by decide) he4 hd)))
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p + 1) hC
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (core_two_dvd.trans hsub) (core_eleven_dvd.trans hsub)
  omega

end OMA.Erdos1052Z11RequiredExponents
