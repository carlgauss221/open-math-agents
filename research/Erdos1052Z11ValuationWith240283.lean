import Erdos1052H2Z229

namespace OMA.Erdos1052Z11ValuationWith240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def core : Finset ℕ := {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 240283}

private theorem valuation_ge_38 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hm : m % 4 = 2) : 38 ≤ m := by
  have h36 : 2 ^ 36 ∣ ∏ p ∈ core, (p + 1) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  have h36P := h36.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hC)
  have heven : 2 ∣ 1 + 11 ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have hd : 2 ^ 37 ∣ 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p := by
    rw [← E]
    simpa [Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      ((mul_dvd_mul heven h36P).mul_left (2 ^ m + 1))
  have hnz : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hprod : (∏ p ∈ P, p).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨p, hp, hd₂⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p => p)).mp h
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd₂).symm
  have hbig := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by positivity) hnz)).mp hd
  rw [Nat.factorization_mul (by positivity) hnz,
    Nat.factorization_mul (by positivity) (by positivity)] at hbig
  simp only [Finsupp.add_apply, Nat.prime_two.factorization_pow,
    (by decide : Nat.Prime 11).factorization_pow, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 11), hprod, Nat.add_zero] at hbig
  omega

private theorem thirteen_dvd_binary {m : ℕ} (hm : m % 4 = 2) (h3 : 3 ∣ m) :
    13 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 12 * j + 6 := ⟨m / 12, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem binary58_prime : Nat.Prime 107367629 := by norm_num

/-- The shared-source branch with 1783 and 1933 requires a larger exponent of 2.
The proof uses the exact balance and seven checked witnesses in the binary term. -/
theorem valuation_ge_94_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hm20 : m % 20 ≠ 10) (hm28 : m % 28 ≠ 14)
    (h13 : 13 ∉ P) (hC : core ⊆ P) : 94 ≤ m := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  have F := (facts hP hK E).2.1
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  have hm3 : ¬ 3 ∣ m := fun h => h13 (F 13 (by decide) (by decide) (by decide) (thirteen_dvd_binary hm h))
  have ban {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hq5 : q ≠ 5)
      (hd : q ∣ 2 ^ m + 1) (bad : 3 ∣ q + 1 ∨ 5 ∣ q + 1) : False := by
    have hmem := F q hq hq2 (by simpa using hq11) hd
    exact bad.elim (fun hb => hq5 (h3 q hmem hb)) (h5 q hmem)
  have hm3mod : m % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
  have low := valuation_ge_38 hP E hC hm
  by_contra! hlt
  have cases : m = 38 ∨ m = 46 ∨ m = 58 ∨ m = 62 ∨ m = 74 ∨ m = 82 ∨ m = 86 := by
    first | omega | (interval_cases m <;> omega)
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ban (q := 229) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ban (q := 1013) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ban binary58_prime (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ban (q := 8681) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ban (q := 149) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ban (q := 10169) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ban (q := 173) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem sixty_one_dvd_seed {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num


/-- In H1 of the 1933 reduction, the subcase with 1783 and 240283
has a two-adic exponent at least 94. -/
theorem valuation_ge_94 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (hm20 : padicValNat 2 n % 20 ≠ 10) (hm28 : padicValNat 2 n % 28 ≠ 14)
    (h13 : ¬ 13 ∣ n)
    (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h967 : 967 ∣ n) (h1783 : 1783 ∣ n)
    (h1933 : 1933 ∣ n) (h240283 : 240283 ∣ n) : 94 ≤ padicValNat 2 n := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP (by decide) (by decide) E hm
  have h223P := hmem (by decide : Nat.Prime 223) (by decide) (by decide) h223
  have h240283P := hmem (by norm_num : Nat.Prime 240283) (by decide) (by decide) h240283
  have h61P := F7 61 (by decide) (by decide) (by decide) (sixty_one_dvd_seed he)
  have hC : core ⊆ P := by
    intro q hq
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61P (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 240283 h240283P (by decide)
    · exact h61P
    · exact F1 127 (by decide) (by decide) (by decide) 240283 h240283P (by decide)
    · exact h223P
    · exact hmem (by decide) (by decide) (by decide) h241
    · exact hmem (by decide) (by decide) (by decide) h967
    · exact hmem (by decide) (by decide) (by decide) h1783
    · exact hmem (by decide) (by decide) (by decide) h1933
    · exact h240283P

  have h13P : 13 ∉ P := by
    intro hp
    exact h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  exact valuation_ge_94_of_balance hP E hm hm20 hm28 h13P hC

end OMA.Erdos1052Z11ValuationWith240283
