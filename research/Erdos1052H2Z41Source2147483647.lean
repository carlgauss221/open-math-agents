import Erdos1052H2Z41ExcludeSharedPair

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier leaf_supplier_cofactor cofactor_exponents_below
  from Erdos1052H2Z41LeafSources

/-- The core containing the common source and 2147483647 puts every additional
simple prime above 2084801713. -/
theorem simple_prime_cutoff_with_2147483647 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hCore : sharedSourceCore ⊆ P) (h214 : 2147483647 ∈ P)
    (hp : p ∈ P) (hpOut : p ∉ insert 2147483647 sharedSourceCore) : 2084801714 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (2084801713 : ℚ)) *
      ∏ q ∈ insert 2147483647 sharedSourceCore, (1 + 1 / (q : ℚ)) := by
    norm_num [sharedSourceCore, coreWith33554167, coreWith131071,
      Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h214 hCore) hcap p hp hpOut)

set_option maxHeartbeats 800000 in
private theorem small_pure_multiplier_2147483647 {i j : ℕ}
    (hsmall : 2 ^ i * 41 ^ j < 6724)
    (hp : (2 * 2147483647 * (2 ^ i * 41 ^ j) - 1).Prime) :
    False := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 13) (l := 3) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 9241 ∣ 4294967293) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8589934587) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 17179869175) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 34359738351) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 68719476703) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 137438953407) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 274877906815) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 549755813631) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1099511627263) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2199023254527) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 4398046509055) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8796093018111) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 17592186036223) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 176093659053) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 139 ∣ 352187318107) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 704374636215) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 1408749272431) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2817498544863) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 103 ∣ 5634997089727) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11269994179455) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 197 ∣ 22539988358911) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3929 ∣ 7219840021213) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14439680042427) (by decide) (by decide) hp

set_option maxHeartbeats 800000 in
private theorem small_pure_multiplier_16777183 {i j : ℕ}
    (hsmall : 2 ^ i * 41 ^ j < 6724)
    (hp : (2 * 16777183 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 16777183 * (2 ^ i * 41 ^ j) - 1 = 2751458011 := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 13) (l := 3) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 33554365) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 67108731) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 134217463) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 268434927) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 536869855) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1073739711) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 2147479423) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4294958847) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8589917695) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17179835391) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 33773 ∣ 34359670783) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 68719341567) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 137438683135) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1375729005) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5502916023) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 11005832047) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22011664095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 44023328191) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 88046656383) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 176093312767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 56404889245) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 112809778491) (by decide) (by decide) hp).elim

/-- Every simple prime supplying 2147483647 has the indicated lower bound. -/
theorem supplier_bound_for_2147483647_with_2147483647 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : sharedSourceCore ⊆ P)
    (hp : p ∈ P) (hd : 2147483647 ∣ p + 1) : 28879360084855 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 6724 := by clear * - ht hsmall; omega
  have hpval : p = 2 * 2147483647 * t - 1 := by omega
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨a, ha⟩ := h3361
    have hacase : a = 1 ∨ a = 2 := by omega
    rcases hacase with rfl | rfl
    · have hpeq : p = 14435385075133 := by omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 14435385075133) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)
    · have hpeq : p = 28870770150267 := by omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28870770150267) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)
  · have hOldCore : coreWith131071 ⊆ P :=
      (by decide : coreWith131071 ⊆ sharedSourceCore).trans hCore
    obtain ⟨i, j, htE⟩ := leaf_supplier_cofactor hP E hm4 hOldCore hp
      (by decide : 166784 < 2147483647) ht htpos htlt h3361
    rw [htE] at htlt hpval
    have hResult := small_pure_multiplier_2147483647 htlt (hpval ▸ (hP p hp).1)
    exact hResult

/-- In the 2147483647 branch, the missing prime 2751458011 leaves only large
simple sources of 16777183. -/
theorem supplier_bound_for_16777183_with_2147483647 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : sharedSourceCore ⊆ P) (h214 : 2147483647 ∈ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) : 225619556983 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 6724 := by clear * - ht hsmall; omega
  have hpval : p = 2 * 16777183 * t - 1 := by omega
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨a, ha⟩ := h3361
    have hacase : a = 1 ∨ a = 2 := by omega
    rcases hacase with rfl | rfl
    · have hpeq : p = 112776224125 := by omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 112776224125) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)
    · have hpeq : p = 225552448251 := by omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 225552448251) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)
  · have hOldCore : coreWith131071 ⊆ P :=
      (by decide : coreWith131071 ⊆ sharedSourceCore).trans hCore
    obtain ⟨i, j, htE⟩ := leaf_supplier_cofactor hP E hm4 hOldCore hp
      (by decide : 166784 < 16777183) ht htpos htlt h3361
    rw [htE] at htlt hpval
    have hResult := small_pure_multiplier_16777183 htlt (hpval ▸ (hP p hp).1)
    have hn275 (h275 : 2751458011 ∈ P) : False :=
      impossible_shared_pair hP E hm4 he (Finset.insert_subset h214 (Finset.insert_subset h275 hCore))
    exact hn275 ((hpval.trans hResult) ▸ hp)

end OMA.Erdos1052Z41With26407
