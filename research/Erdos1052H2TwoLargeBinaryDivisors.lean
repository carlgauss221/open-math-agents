import Erdos1052H2SmallValuationSources147456

namespace OMA.Erdos1052H2TwoLargeBinaryDivisors

open scoped BigOperators
open OMA.Erdos1052H2BinaryCutoff122880 (five_and_thirteen_simple_of_three_dvd)
open OMA.Erdos1052H2SmallValuationSources147456 (binary_prime_cutoff_of_three_dvd_lt_147456)
open OMA.Erdos1052H2ThreeDivisibilityIndex24576 (valuation_choices_below_147456_of_three_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem binary_factorization (p : ℕ) :
    let a : ℕ := 4 ^ p
    (a + 1) * (a * (a - 1) + 1) = 2 ^ (6 * p) + 1 := by
  dsimp only
  have h3 : ((4 : ℕ) ^ p) ^ 3 = 2 ^ (6 * p) := by
    have hbase : (4 : ℕ) = 2 ^ (2 : ℕ) := by decide
    rw [hbase, ← pow_mul, ← pow_mul, show 2 * (p * 3) = 6 * p by omega]
  rw [← h3]
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero p (by decide : (4 : ℕ) ≠ 0))
  rw [ht]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

private theorem large_factor_has_prime_besides_five_thirteen {A B : ℕ}
    (hlarge : 65 < A) (hd : A ∣ B) (h25 : ¬ 25 ∣ B) (h169 : ¬ 169 ∣ B) :
    ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ q ≠ 5 ∧ q ≠ 13 := by
  by_contra! hn
  have hA : A ≠ 0 := by omega
  have hsubset : A.primeFactors ⊆ ({5, 13} : Finset ℕ) := by
    intro q hq
    obtain ⟨hPrime, hqA, _⟩ := Nat.mem_primeFactors.mp hq
    have he : q = 5 ∨ q = 13 := by
      by_cases h : q = 5
      · exact Or.inl h
      · exact Or.inr (hn q hPrime hqA h)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using he
  have hf5 : A.factorization 5 < 2 := by
    by_contra! h
    exact h25 (((Nat.Prime.pow_dvd_iff_le_factorization
      (p := 5) (k := 2) (by decide) hA).mpr h).trans hd)
  have hf13 : A.factorization 13 < 2 := by
    by_contra! h
    exact h169 (((Nat.Prime.pow_dvd_iff_le_factorization
      (p := 13) (k := 2) (by decide) hA).mpr h).trans hd)
  have hpowdvd : A ∣ ∏ p ∈ A.primeFactors, p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hA]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := hsubset hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    have hexp : A.factorization p ≤ 1 := by rcases hp' with rfl | rfl <;> omega
    simpa only [pow_one] using (pow_dvd_pow p hexp)
  have hd65 : A ∣ 65 := by
    refine hpowdvd.trans ?_
    have hs := Finset.prod_dvd_prod_of_subset A.primeFactors ({5, 13} : Finset ℕ)
      (fun q => q) hsubset
    simpa only [Finset.prod_pair (by decide : (5 : ℕ) ≠ 13),
      show (5 : ℕ) * 13 = 65 by decide] using hs
  exact (by omega : ¬ A ≤ 65) (Nat.le_of_dvd (by decide) hd65)

private theorem no_common_prime_between_binary_factors {p q : ℕ}
    (hq : q.Prime)
    (ha : q ∣ 4 ^ p + 1)
    (hb : q ∣ 4 ^ p * (4 ^ p - 1) + 1) : False := by
  let _ : Fact q.Prime := ⟨hq⟩
  let a : ℕ := 4 ^ p
  have ha1 : 1 ≤ a := Nat.succ_le_of_lt (by dsimp [a]; positivity)
  have hcastA := (ZMod.natCast_eq_zero_iff (a + 1) q).mpr ha
  have hcastB := (ZMod.natCast_eq_zero_iff (a * (a - 1) + 1) q).mpr hb
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_one] at hcastA hcastB
  have hneg : (a : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hcastA
  rw [hneg] at hcastB
  have hcast3 : ((3 : ℕ) : ZMod q) = 0 := by norm_num at hcastB ⊢; exact hcastB
  have hq3 : q = 3 :=
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp hcast3)
  rw [hq3] at ha
  have hmod : 4 ^ p % 3 = 1 := by rw [Nat.pow_mod]; simp
  omega

/-- Each of the two coprime factors of the binary term has a prime
outside the exceptional set consisting of five and thirteen. -/
theorem exists_distinct_binary_primes {p : ℕ}
    (hp : 4 ≤ p) (h25 : ¬ 25 ∣ 2 ^ (6 * p) + 1) (h169 : ¬ 169 ∣ 2 ^ (6 * p) + 1) :
    let a : ℕ := 4 ^ p
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ a + 1 ∧ r ∣ a * (a - 1) + 1 ∧
      q ≠ 5 ∧ q ≠ 13 ∧ r ≠ 5 ∧ r ≠ 13 := by
  dsimp only
  have ha : 256 ≤ (4 : ℕ) ^ p := by
    have hb : (4 : ℕ) ^ 4 ≤ 4 ^ p := Nat.pow_le_pow_right (by decide : (4 : ℕ) > 0) hp
    simpa only [show (4 : ℕ) ^ 4 = 256 by decide] using hb
  have hsecond : 65 < 4 ^ p * (4 ^ p - 1) + 1 := by
    have h := Nat.mul_le_mul (show 256 ≤ (4 : ℕ) ^ p from ha)
      (show 1 ≤ (4 : ℕ) ^ p - 1 by omega)
    omega
  have hEq := binary_factorization p
  dsimp only at hEq
  have hA : 4 ^ p + 1 ∣ 2 ^ (6 * p) + 1 := by rw [← hEq]; exact dvd_mul_right _ _
  have hC : 4 ^ p * (4 ^ p - 1) + 1 ∣ 2 ^ (6 * p) + 1 := by rw [← hEq]; exact dvd_mul_left _ _
  obtain ⟨q, hq, hqd, hq5, hq13⟩ := large_factor_has_prime_besides_five_thirteen
    (by omega) hA h25 h169
  obtain ⟨r, hr, hrd, hr5, hr13⟩ := large_factor_has_prime_besides_five_thirteen
    hsecond hC h25 h169
  exact ⟨q, r, hq, hr, fun he => no_common_prime_between_binary_factors hq hqd (he ▸ hrd),
    hqd, hrd, hq5, hq13, hr5, hr13⟩

/-- In the certified valuation window, the two factors of the binary term
force two distinct large primes each occurring to the first power in n. -/
theorem two_large_simple_divisors_of_binary_term {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 147456) :
    let a : ℕ := 4 ^ (padicValNat 2 n / 6)
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ a + 1 ∧ r ∣ a * (a - 1) + 1 ∧
      10207256677 ≤ q ∧ 10207256677 ≤ r ∧
      q ∣ n ∧ r ∣ n ∧ n.factorization q = 1 ∧ n.factorization r = 1 := by
  dsimp only
  let p := padicValNat 2 n / 6
  have hmIndex : padicValNat 2 n = 6 * p := by dsimp [p]; omega
  have hcases := valuation_choices_below_147456_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hp : 4 ≤ p := by dsimp [p]; omega
  obtain ⟨_, h25, h169⟩ := five_and_thirteen_simple_of_three_dvd h hZ hS h4 h3
  rw [hmIndex] at h25 h169
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd, hq5, hq13, hr5, hr13⟩ :=
    exists_distinct_binary_primes hp h25 h169
  have hEq := binary_factorization p
  dsimp only at hEq
  have hBq : q ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hmIndex, ← hEq]
    exact hqd.trans (dvd_mul_right _ _)
  have hBr : r ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hmIndex, ← hEq]
    exact hrd.trans (dvd_mul_left _ _)
  have bound (s : ℕ) (hs : s.Prime) (hd : s ∣ 2 ^ padicValNat 2 n + 1) (h5 : s ≠ 5)
      (h13 : s ≠ 13) : 10207256677 ≤ s := by
    rcases binary_prime_cutoff_of_three_dvd_lt_147456 h hZ hS h4 hm h3 hlt hs hd with h | h | h
    · exact (h5 h).elim
    · exact (h13 h).elim
    · exact h
  have hqB := bound q hq hBq hq5 hq13
  have hrB := bound r hr hBr hr5 hr13
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have simple_in_n (t : ℕ) (hp : t.Prime) (hd : t ∣ 2 ^ padicValNat 2 n + 1)
      (hB : 10207256677 ≤ t) : t ∣ n ∧ n.factorization t = 1 := by
    have ht2 : t ≠ 2 := by omega
    have htz : t ≠ z := by rcases hZ with rfl | rfl | rfl <;> omega
    have ht := F2 t hp ht2 (by simpa using htz) hd
    have htN := Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1
    exact ⟨Nat.dvd_of_mem_primeFactors htN, hs t htN ht2 htz⟩
  obtain ⟨hqn, hq1⟩ := simple_in_n q hq hBq hqB
  obtain ⟨hrn, hr1⟩ := simple_in_n r hr hBr hrB
  exact ⟨q, r, hq, hr, hqr, hqd, hrd, hqB, hrB, hqn, hrn, hq1, hr1⟩

end OMA.Erdos1052H2TwoLargeBinaryDivisors
