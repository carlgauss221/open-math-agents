import Erdos1052H2Z41RequiredSharedDivisor

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier leaf_supplier_cofactor cofactor_exponents_below
  from Erdos1052H2Z41LeafSources

set_option maxHeartbeats 800000 in
private theorem small_pure_multiplier_2751458011 {i j : ℕ}
    (hsmall : 2 ^ i * 41 ^ j < 6724)
    (hp : (2 * 2751458011 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 2751458011 * (2 ^ i * 41 ^ j) - 1 = 22539944026111 := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 13) (l := 3) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 5502916021) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11005832043) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 22011664087) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 44023328175) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 88046656351) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 176093312703) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 37309 ∣ 352186625407) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 704373250815) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1408746501631) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2817493003263) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 5634986006527) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11269972013055) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 225619556901) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 4813 ∣ 451239113803) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 902478227607) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1804956455215) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3609912910431) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 7219825820863) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14439651641727) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 28879303283455) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 9250401832981) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 18500803665963) (by decide) (by decide) hp).elim

/-- Below 37001607331927, only 22539944026111 can be a simple source of 2751458011. -/
theorem simple_source_gap_for_2751458011 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : sharedSourceCore ⊆ P)
    (hp : p ∈ P) (hd : 2751458011 ∣ p + 1) : p = 22539944026111 ∨ 37001607331927 ≤ p := by
  by_cases hlarge : 37001607331927 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 6724 := by clear * - ht hlarge; omega
  have hpval : p = 2 * 2751458011 * t - 1 := by omega
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨a, ha⟩ := h3361
    have hacase : a = 1 ∨ a = 2 := by omega
    rcases hacase with rfl | rfl
    · have hpeq : p = 18495300749941 := by omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 18495300749941) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)).elim
    · have hpeq : p = 36990601499883 := by omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 36990601499883) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)).elim
  · have hOldCore : coreWith131071 ⊆ P :=
      (by decide : coreWith131071 ⊆ sharedSourceCore).trans hCore
    obtain ⟨i, j, htE⟩ := leaf_supplier_cofactor hP E hm4 hOldCore hp
      (by decide : 166784 < 2751458011) ht htpos htlt h3361
    rw [htE] at htlt hpval
    exact hpval.trans (small_pure_multiplier_2751458011 htlt (hpval ▸ (hP p hp).1))

/-- In the common-source case there is at most one simple source of 2751458011. -/
theorem simple_source_unique_for_2751458011 {m e p r : ℕ} {P : Finset ℕ}
    (hP : ∀ s ∈ P, s.Prime ∧ s ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ s ∈ P, (s + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ s ∈ P, s)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : sharedSourceCore ⊆ P)
    (hp : p ∈ P) (hr : r ∈ P) (hdp : 2751458011 ∣ p + 1) (hdr : 2751458011 ∣ r + 1) : p = r := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h275 := requires_2751458011_with_shared_source hP E hm4 he hCore
  exact F3 2751458011 (hP 2751458011 h275).1 (by decide) (by decide) p hp r hr hdp hdr

end OMA.Erdos1052Z41With26407
