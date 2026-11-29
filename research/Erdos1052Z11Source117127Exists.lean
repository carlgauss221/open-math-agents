import Erdos1052H2Z229
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source117127Exists

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private theorem simple_supplier_exists {P : Finset ℕ} {m e q : ℕ}
    (hq : q.Prime) (hqP : q ∈ P) (hm : ¬ q ∣ 2 ^ m + 1) (he : ¬ q ∣ 11 ^ e + 1)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hd : q ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left _
  rcases hq.dvd_mul.mp hd with h | h
  · exact ((hq.dvd_mul.mp h).elim hm (by simpa [Nat.add_comm] using he)).elim
  · exact (Prime.dvd_finsetProd_iff hq.prime _).mp h

private theorem odd_period_avoids_seed {b t j : ℕ} (ht : Odd t)
    (hperiod : (b : ZMod 117127) ^ t = 1) : ¬ 117127 ∣ b ^ j + 1 := by
  intro hd
  have h0 := (ZMod.natCast_eq_zero_iff (b ^ j + 1) 117127).mpr hd
  have h1 : (b : ZMod 117127) ^ j + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
  have hneg : (b : ZMod 117127) ^ j = -1 := eq_neg_of_add_eq_zero_left h1
  have hpow := congrArg (fun x : ZMod 117127 => x ^ t) hneg
  change ((b : ZMod 117127) ^ j) ^ t = (-1 : ZMod 117127) ^ t at hpow
  rw [← pow_mul, Nat.mul_comm j t, pow_mul, hperiod, one_pow, ht.neg_one_pow] at hpow
  exact (by decide : (1 : ZMod 117127) ≠ -1) hpow

private theorem checked_period {b t : ℕ} (h : t < 2 ^ 16)
    (hcheck : squarePower 117127 b 16 t = 1) : (b : ZMod 117127) ^ t = 1 := by
  have hmod := (squarePower_modEq 117127 b 16 t h).symm
  rw [hcheck] at hmod
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (b ^ t) 1 117127).mpr hmod

/-- The prime 117127 can only have its source among the simple successors. -/
theorem source_117127_exists_unique_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hq : 117127 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 117127 ∣ p + 1 := by
  have h1 : ¬ 117127 ∣ 2 ^ m + 1 :=
    odd_period_avoids_seed (b := 2) (t := 58563) (by decide)
      (checked_period (by decide) (by decide))
  have h2 : ¬ 117127 ∣ 11 ^ e + 1 :=
    odd_period_avoids_seed (b := 11) (t := 19521) (by decide)
      (checked_period (by decide) (by decide))
  have hprime := (hP 117127 hq).1
  obtain ⟨p, hp, hpd⟩ := simple_supplier_exists hprime hq h1 h2 E
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : (11 : ℕ).Prime)).mp (hr.dvd_of_dvd_pow hd))
  have F3 := (facts hP hK E).2.2.1
  refine ⟨p, ⟨hp, hpd⟩, ?_⟩
  rintro r ⟨hr, hrd⟩
  exact F3 117127 hprime (by decide) (by decide) r hr p hp hrd hpd

end OMA.Erdos1052Z11Source117127Exists
