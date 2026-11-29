import Erdos1052H2Z23FurtherBranches

/-!
# The branch with 16927 and 131071 in the z = 23 case

A simple prime supplies 131071. Its only possibility below 12058531 is
4194271. Adding that prime to the compulsory set rules out every other
simple prime smaller than 303090504.
-/

namespace OMA.Erdos1052Z23With16927Mersenne

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (doubleCore additional_prime_bounds_after_branches)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The compulsory simple primes in the branch containing 131071. -/
def core : Finset ℕ := insert 131071 (insert 16927 doubleCore)

private theorem simple_core_subset {P : Finset ℕ}
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16927 : 16927 ∈ P) (h131071 : 131071 ∈ P) : core ⊆ P :=
  Finset.insert_subset h131071 (Finset.insert_subset h16927
    (Finset.insert_subset h8191 (Finset.insert_subset h8461 hS)))

private theorem prime_support {e : ℕ} : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))

/-- The competing first extensions cannot occur when 131071 does. -/
theorem excludes_other_extensions {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16927 : 16927 ∈ P) (h131071 : 131071 ∈ P) :
    194671 ∉ P ∧ 262111 ∉ P ∧ 524287 ∉ P ∧ 1083391 ∉ P := by
  have hcut := (additional_prime_bounds_after_branches hP E hS h8191 h8461).2.2.2 h16927 h131071
  exact ⟨fun hp => (by decide : ¬ 4137022 ≤ 194671) (hcut _ hp (by decide)),
    fun hp => (by decide : ¬ 4137022 ≤ 262111) (hcut _ hp (by decide)),
    fun hp => (by decide : ¬ 4137022 ≤ 524287) (hcut _ hp (by decide)),
    fun hp => (by decide : ¬ 4137022 ≤ 1083391) (hcut _ hp (by decide))⟩

private theorem small_supplier_options {k : ℕ} (hl : 16 ≤ k) (hu : k < 46)
    (hp : (2 * 131071 * k - 1).Prime) :
    k = 16 ∨ k = 31 ∨ k = 39 := by
  interval_cases k
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4456413) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 4718555) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1747 ∣ 4980697) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5242839) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 5504981) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 61 ∣ 5767123) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 6029265) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1873 ∣ 6291407) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 823 ∣ 6553549) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 6815691) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 7077833) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7339975) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7602117) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 7864259) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8388543) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8650685) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8912827) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9174969) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 109 ∣ 9437111) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 9699253) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9961395) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 10485679) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 10747821) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 347 ∣ 11009963) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 11272105) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11534247) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 11796389) (by decide) (by decide) hp).elim

/-- A simple prime supplying 131071 is 4194271 or is at least 12058531. -/
theorem small_supplier_or_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16927 : 16927 ∈ P) (h131071 : 131071 ∈ P) (hp : p ∈ P) (hd : 131071 ∣ p + 1) :
    p = 4194271 ∨ 12058531 ≤ p := by
  by_cases hbig : 12058531 ≤ p
  · exact Or.inr hbig
  left
  have hcut := (additional_prime_bounds_after_branches hP E hS h8191 h8461).2.2.2 h16927 h131071
  have hOdd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  have hcop : Nat.Coprime 2 131071 := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hmin : 262141 ≤ p := by clear * - hk; omega
  have hnot : p ∉ core := by
    intro h
    simp only [core, doubleCore, largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at h
    clear * - h hmin
    omega
  have hlarge : 4137022 ≤ p := hcut p hp hnot
  have hl : 16 ≤ k := by clear * - hk hlarge; omega
  have hu : k < 46 := by clear * - hk hbig; omega
  have hpForm : p = 2 * 131071 * k - 1 := by clear * - hk; omega
  have hPrime : (2 * 131071 * k - 1).Prime := hpForm ▸ (hP p hp).1
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP prime_support E
  obtain ⟨_, _, _, hthree⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm4
  rcases small_supplier_options hl hu hPrime with rfl | rfl | rfl
  · simpa using hpForm
  · have heq : p = 8126401 := by simpa using hpForm
    have hd31 : 31 ∣ p + 1 := heq.symm ▸ (by decide : 31 ∣ 8126401 + 1)
    have h31 := F1 31 (by norm_num) (by decide) (by decide) p hp hd31
    exact ((by decide : ¬ 4137022 ≤ 31) (hcut 31 h31 (by decide))).elim
  · have heq : p = 10223537 := by simpa using hpForm
    have hd3 : 3 ∣ p + 1 := heq.symm ▸ (by decide : 3 ∣ 10223537 + 1)
    have h5 := hthree p hp hd3
    clear * - heq h5
    omega

/-- If 4194271 supplies 131071, every additional simple prime is at least 303090504. -/
theorem extra_prime_bound_with_4194271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16927 : 16927 ∈ P) (h131071 : 131071 ∈ P) (h4194271 : 4194271 ∈ P) :
    ∀ p ∈ P, p ∉ insert 4194271 core → 303090504 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (303090503 : ℚ)) *
      ∏ p ∈ insert 4194271 core, (1 + 1 / (p : ℚ)) := by
    norm_num [core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  have hsub := Finset.insert_subset h4194271 (simple_core_subset hS h8191 h8461 h16927 h131071)
  intro p hp hnot
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsub hcap p hp hnot)

/-- The branch containing 131071 has a unique simple supplier in the indicated range. -/
theorem source_of_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 2 ∣ e) (hS : largeCasePrimes ⊆ P)
    (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16927 : 16927 ∈ P) (h131071 : 131071 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 131071 ∣ p + 1 ∧ (p = 4194271 ∨ 12058531 ≤ p) := by
  have hm : 2 ∣ m := by omega
  obtain ⟨p, hp, hd⟩ := OMA.Erdos1052Z23Suppliers.has_supplier_of_mod_four_three
    hP E hm he h131071 (by decide)
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP prime_support E
  exact ⟨p, ⟨hp, hd, small_supplier_or_large hP E hm4 hS h8191 h8461 h16927 h131071 hp hd⟩,
    fun q hq => F3 131071 (by norm_num) (by decide) (by decide) q hq.1 p hp hq.2.1 hd⟩

/-- In the small-supplier case, 4194271 itself requires a simple source of at least 303090504. -/
theorem source_of_4194271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 2 ∣ e) (hS : largeCasePrimes ⊆ P)
    (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16927 : 16927 ∈ P)
    (h131071 : 131071 ∈ P) (h4194271 : 4194271 ∈ P) :
    ∃! q : ℕ, q ∈ P ∧ 4194271 ∣ q + 1 ∧ 303090504 ≤ q := by
  have hm : 2 ∣ m := by omega
  obtain ⟨q, hq, hd⟩ := OMA.Erdos1052Z23Suppliers.has_supplier_of_mod_four_three
    hP E hm he h4194271 (by decide)
  have htwo : 2 ∣ q + 1 := by
    have hOdd := (hP q hq).1.eq_two_or_odd.resolve_left (hP q hq).2
    clear * - hOdd
    omega
  have hcop : Nat.Coprime 2 4194271 := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
  have hmin := Nat.le_of_dvd (by positivity : 0 < q + 1) (hcop.mul_dvd_of_dvd_of_dvd htwo hd)
  have hout : q ∉ insert 4194271 core := by
    intro hn
    simp only [core, doubleCore, largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hn
    clear * - hmin hn
    omega
  have hbound := extra_prime_bound_with_4194271 hP E hS h8191 h8461 h16927 h131071 h4194271 q hq hout
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP prime_support E
  exact ⟨q, ⟨hq, hd, hbound⟩,
    fun r hr => F3 4194271 (hP _ h4194271).1 (by decide) (by decide) r hr.1 q hq hr.2.1 hd⟩

/-- Direct form for a large solution in the 16927 and 131071 branch. -/
theorem unique_prime_supplying_131071_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h131071 : 131071 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 23 ∧ 131071 ∣ p + 1 ∧
      (p = 4194271 ∨ 12058531 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  obtain ⟨h733, h367⟩ := OMA.Erdos1052Z23No733.divisors_of_large_h2 h hS he h4 ha
  have h823 := OMA.Erdos1052Z23Requires823.divisor_823_of_large_h2 h hS he h4 ha
  have h4231 := OMA.Erdos1052Z23Requires4231.divisor_4231_of_large_h2 h hS he h4 ha
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have h823P := memP 823 (by norm_num) (by decide) (by decide) h823
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ n.factorization 23 → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP hz (by decide) E h4
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hCore : largeCasePrimes ⊆ P := by
    intro r hr
    simp only [largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact h7P
    · exact h13P
    · exact h103P
    · exact memP 367 (by norm_num) (by decide) (by decide) h367
    · exact memP 733 (by norm_num) (by decide) (by decide) h733
    · exact h823P
    · exact memP 4231 (by norm_num) (by decide) (by decide) h4231
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have heven : 2 ∣ n.factorization 23 := by clear * - he; omega
  obtain ⟨h8191, h8461⟩ := OMA.Erdos1052Z23SingleExtensions.both_extensions_divide_of_large_h2 h hS he h4 ha
  obtain ⟨p, ⟨hp, hd, hr⟩, huniq⟩ := source_of_131071 hP E h4 heven hCore
    (memP 8191 (by norm_num) (by decide) (by decide) h8191)
    (memP 8461 (by norm_num) (by decide) (by decide) h8461)
    (memP 16927 (by norm_num) (by decide) (by decide) h16927)
    (memP 131071 (by norm_num) (by decide) (by decide) h131071)
  have hp23 : p ≠ 23 := fun eq => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr eq)
  exact ⟨p, ⟨(hP p hp).1, dvd_of_mem p hp, (hP p hp).2, hp23, hd, hr⟩,
    fun q hq => huniq q ⟨memP q hq.1 hq.2.2.1 hq.2.2.2.1 hq.2.1, hq.2.2.2.2⟩⟩

private theorem another_prime_bound {m e p cutoff : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ q ∈ P, q)
    (hS : S ⊆ P) (hp : p ∈ P) (hpout : p ∉ S) (hsmall : p ≤ cutoff)
    (hnum : (2 : ℚ) ≤ (1 + 1 / (cutoff : ℚ)) *
      ((1 + 1 / (cutoff : ℚ)) * ∏ r ∈ S, (1 + 1 / (r : ℚ)))) :
    ∀ q ∈ P, q ∉ insert p S → cutoff + 1 ≤ q := by
  let C := (1 + 1 / (cutoff : ℚ))
  have hpos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have hratio : C ≤ 1 + 1 / (p : ℚ) := by
    dsimp [C]
    gcongr
  have hprod : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have hcap : (2 : ℚ) ≤ C * ∏ r ∈ insert p S, (1 + 1 / (r : ℚ)) := by
    rw [Finset.prod_insert hpout]
    exact hnum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hprod) (by positivity))
  intro r hr hrout
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset hp hS) hcap r hr hrout)

/-- There is at most one additional simple prime below 606181008 in the small-supplier branch. -/
theorem second_extra_prime_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ q ∈ P, q)
    (hcore : core ⊆ P) (h4194271 : 4194271 ∈ P) (hp : p ∈ P)
    (hpout : p ∉ insert 4194271 core) (hsmall : p ≤ 606181007) :
    ∀ q ∈ P, q ∉ insert p (insert 4194271 core) → 606181008 ≤ q := by
  apply another_prime_bound hP E (Finset.insert_subset h4194271 hcore) hp hpout hsmall
  norm_num [core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]

/-- When the prime 308868607 is present too, every remaining simple prime is at least 16201706913. -/
theorem extra_prime_bound_with_308868607 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hcore : core ⊆ P) (h4194271 : 4194271 ∈ P) (h308868607 : 308868607 ∈ P) :
    ∀ p ∈ P, p ∉ insert 308868607 (insert 4194271 core) → 16201706913 ≤ p := by
  let S := insert 308868607 (insert 4194271 core)
  have hnum : (2 : ℚ) ≤ (1 + 1 / (16201706912 : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    norm_num [S, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  have hsub : S ⊆ P := Finset.insert_subset h308868607 (Finset.insert_subset h4194271 hcore)
  intro p hp hnot
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsub hnum p hp hnot)

/-- With 308868607 present there is at most one other simple prime below 32403413825. -/
theorem second_extra_prime_bound_with_308868607 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ q ∈ P, q)
    (hcore : core ⊆ P) (h4194271 : 4194271 ∈ P) (h308868607 : 308868607 ∈ P)
    (hp : p ∈ P) (hpout : p ∉ insert 308868607 (insert 4194271 core)) (hsmall : p ≤ 32403413824) :
    ∀ q ∈ P, q ∉ insert p (insert 308868607 (insert 4194271 core)) → 32403413825 ≤ q := by
  apply another_prime_bound hP E (Finset.insert_subset h308868607 (Finset.insert_subset h4194271 hcore))
    hp hpout hsmall
  norm_num [core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]

/-- The two small candidates for sources of 8191 and 8461 cannot coexist in this branch. -/
theorem excludes_two_candidate_sources {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hcore : core ⊆ P) (h4194271 : 4194271 ∈ P) (h308868607 : 308868607 ∈ P)
    (h25512933631 : 25512933631 ∈ P) : 26353916671 ∉ P := by
  intro hp
  have hb := second_extra_prime_bound_with_308868607 hP E hcore h4194271 h308868607
    h25512933631 (by decide) (by decide) 26353916671 hp (by decide)
  exact (by decide : ¬ 32403413825 ≤ 26353916671) hb

end OMA.Erdos1052Z23With16927Mersenne
