import Erdos1052H2Z53Without6781

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)

/-- If 53887 is absent, a source with 421 as its least simple prime
divisor has to be at least 862207. -/
theorem supplier_421_kept_ge_862207_of_mem_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hn53887 : 53887 ∉ P) (hp : p ∈ P) (hd : 421 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → 421 ≤ q) :
    862207 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by omega
  have hlim : k < 2048 := by omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hOddFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hc53 : c ∉ ({53} : Finset ℕ) := Finset.notMem_singleton.mpr hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left 421
    have hcP := F1 c hc hc2 hc53 p hp hcd
    have hclo := hmin c hc hc2 hc53 hcd
    have hchi := Nat.le_of_dvd hkpos hck
    have hcCore : c ∈ core8191 := by
      by_contra hnc
      have hcFar := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).1 c hcP hnc
      omega
    have hcEq : c = 421 := by
      simp only [core8191, Finset.mem_insert, Finset.mem_singleton] at hcCore
      omega
    rw [hcEq] at hck
    exact F6 421 (by norm_num) (by decide) (by decide) p hp
      (hk.symm ▸ Nat.mul_dvd_mul_left 421 hck)
  obtain ⟨i, j, hkform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hOddFactors
  have hi : i ≤ 10 := by
    by_contra! hi
    have hh : 2048 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    exact (by omega : ¬ 2048 ≤ k)
      (hkform ▸ hh.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hj : j ≤ 1 := by
    by_contra! hj
    have hh : 53 ^ 2 ≤ 53 ^ j := Nat.pow_le_pow_right (by decide : 0 < 53) hj
    exact (by omega : ¬ 53 ^ 2 ≤ k)
      (hkform ▸ hh.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hpEq : p = 421 * (2 ^ i * 53 ^ j) - 1 := by rw [← hkform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  have hp53887 : p ≠ 53887 := fun h => hn53887 (h ▸ hp)
  rw [hpEq] at hpPr hp53887
  rw [hkform] at hlim
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr
  all_goals norm_num at hp53887


end OMA.Erdos1052Z53With421.Branch8191
