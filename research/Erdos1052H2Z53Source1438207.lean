import Erdos1052H2Z53Source176383
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private core_with_430783_subset from Erdos1052H2Z53CutoffWith430783

private def divisorsOfSmallSuccessors : Fin 3 → Array ℕ := ![
  #[0, 709, 3, 5, 3, 29, 3, 5, 3, 7, 3, 5, 3, 2137, 3],
  #[0, 3, 0, 3, 5, 3, 19, 3, 5],
  #[0, 5, 3, 18049]]

private def checkedSuccessor (i : Fin 15) (j : Fin 3) : Bool :=
  let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ)
  let p := 1438207 * k - 1
  let d := (divisorsOfSmallSuccessors j).getD i 0
  if 0 < (i : ℕ) ∧ k < 27134 ∧ p ≠ 304899883 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (j : Fin 3) : Bool :=
  (List.finRange 15).all fun i => checkedSuccessor i j

private theorem checked_rows (j : Fin 3) : checkedRow j = true := by
  fin_cases j <;> rfl

private theorem small_successor_eq {i j : ℕ} (hi0 : 0 < i) (hi : i < 15) (hj : j < 3)
    (hlim : 2 ^ i * 53 ^ j < 27134)
    (hp : (1438207 * (2 ^ i * 53 ^ j) - 1).Prime) :
    1438207 * (2 ^ i * 53 ^ j) - 1 = 304899883 := by
  by_contra hn
  have ht := checked_rows ⟨j, hj⟩
  simp only [checkedRow, List.all_eq_true] at ht
  have hc := ht ⟨i, hi⟩ (by simp)
  have hguard : 0 < i ∧ 2 ^ i * 53 ^ j < 27134 ∧ 1438207 * (2 ^ i * 53 ^ j) - 1 ≠ 304899883 :=
    ⟨hi0, hlim, hn⟩
  simp only [checkedSuccessor, if_pos hguard, decide_eq_true_eq] at hc
  exact Nat.not_prime_of_dvd_of_lt hc.2.2 hc.1 hc.2.1 hp

/-- The only simple source of 1438207 below 39024308737 is 304899883. -/
theorem supplier_1438207_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : p = 304899883 ∨ 39024308737 ≤ p := by
  by_cases hlarge : 39024308737 ≤ p
  · exact Or.inr hlarge
  left
  have hsmall := Nat.lt_of_not_ge hlarge
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 27134 := by clear * - hk hsmall; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hbig : 433981 < p := by
    have hk2 := Nat.le_of_dvd hkpos hkEven
    clear * - hk hk2
    omega
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h176383 := mem_176383_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hCore : coreWith430783And176383Conditional ⊆ P :=
    Finset.insert_subset h176383 (core_with_430783_subset hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hr hr2 hrdk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrdk.mul_left 1438207
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrdk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ coreWith430783And176383Conditional := by
      by_contra hn
      have hcut := additional_prime_bound_after_forcing_176383 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 r hrP hn
      clear * - hcut hrSmall hlim
      omega
    have hcases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 211 ∨
        r = 421 ∨ r = 3391 ∨ r = 6781 := by
      simp only [coreWith430783And176383Conditional, coreWith430783, coreWithout107773With433981,
        coreWithout107773With524287, coreWithout107773With216991, coreWith53887And131071,
        core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hrSmall hlim
      omega
    have assigned_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1)
        (hsSmall : s ≤ 433981) : False := by
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
      exact (not_le_of_gt hbig) (heq.symm ▸ hsSmall)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact assigned_supplier (hCore (by decide : 5 ∈ _)) (by decide) (by decide)
    · exact h5no p hp hrd
    · exact assigned_supplier (hCore (by decide : 13 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier h176383 (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 430783 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 421 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 53887 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 6781 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 216991 ∈ _)) (by decide) (by decide)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi0 : 0 < i := by
    by_contra! h
    have hi := Nat.eq_zero_of_le_zero h
    rw [hform, hi, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i < 15 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j)
    exact (not_le_of_gt hlim) ((by decide : 27134 ≤ 2 ^ 15).trans (hpow.trans (hform ▸ hle)))
  have hj : j < 3 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) h
    have hle := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    exact (not_le_of_gt hlim) ((by decide : 27134 ≤ 53 ^ 3).trans (hpow.trans (hform ▸ hle)))
  have hpEq : p = 1438207 * (2 ^ i * 53 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  rw [hpEq] at hPr ⊢
  exact small_successor_eq hi0 hi hj (hform ▸ hlim) hPr

end OMA.Erdos1052Z53With421.Branch6781
