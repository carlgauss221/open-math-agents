import Erdos1052H2Z53CutoffWith16381Suppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private no_geometric_divisor_of_odd_period from Erdos1052H2Z53Source53887

private theorem source_127_below_4160773_table {i j a : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 14) (hj : j ≤ 2) (ha : a ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a < 32762)
    (hplo : 430783 ≤ 127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1)
    (hp : (127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1).Prime) :
    127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1 = 430783 := by
  interval_cases i <;> interval_cases j <;> interval_cases a
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 887) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 1069) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

/-- With 16381 in the incomplete 3391 cores, the only simple source of 127
below 4160773 is 430783. -/
theorem supplier_127_cutoff_with_16381 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 430783 ∨ 4160773 ≤ p := by
  by_cases hfar : 4160773 ≤ p
  · exact Or.inr hfar
  left
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E h4 hm he3 h127 h421 h h3391
  have hplo := (supplier_127_eq_or_large_fast hP hzP E h4 hm he3 h127 h421 hp hd).resolve_left
    (fun heq => hn3301 (heq ▸ hp))
  have h27127 := mem_27127_of_mem_16381 hP hzP E h4 hm he h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E h4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have hcut := (additional_prime_cutoffs_with_16381_suppliers hP hzP E h4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783).1
  let C := insert 176383 (insert 107773 (insert 53887 (insert 16381 (insert 27127 core8191))))
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 32762 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E h4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E h4 hm he3
  let T : Finset ℕ := {2, 53, 13}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun h => hnT (by simp [T, h])
    have hr53 : r ≠ 53 := fun h => hnT (by simp [T, h])
    have hr13 : r ≠ 13 := fun h => hnT (by simp [T, h])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 127
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ C := by
      by_contra hnCore
      have hbig := hcut r hrP hnCore
      clear * - hbig hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 127 ∨ r = 211 ∨ r = 421 ∨ r = 3391 ∨ r = 8191 := by
      simp only [C, core8191, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hlim hrSmall
      omega
    have known_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1) (hsSmall : s < 430783) : False := by
      have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
      clear * - heq hplo hsSmall
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hplo
      omega
    · exact h5no p hp hrd
    · exact known_supplier h13 (by decide) (by decide)
    · exact F6 127 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ Nat.mul_dvd_mul_left 127 hrk)
    · exact known_supplier h421 (by decide) (by decide)
    · exact known_supplier h53887 (by decide) (by decide)
    · exact known_supplier h27127 (by decide) (by decide)
    · exact known_supplier h16381 (by decide) (by decide)
  have hi0 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {q b : ℕ} (hq : q.Prime) (hb : 32762 ≤ q ^ (b + 1)) :
      k.factorization q ≤ b := by
    by_contra! h
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (Nat.succ_le_of_lt h)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (q := 2) (b := 14) Nat.prime_two (by decide)
  have hj := exponent_le (q := 53) (b := 2) hz (by decide)
  have ha : k.factorization 13 ≤ 1 := by
    by_contra! h
    have hpow := ((by norm_num : Nat.Prime 13).pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization 13 from Nat.succ_le_of_lt h)
    exact F6 13 (by norm_num) (by decide) (by decide) p hp
      (hk.symm ▸ (show 13 * 13 ∣ k from by simpa only [pow_two] using hpow).mul_left 127)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13 := by
    calc
      k = ∏ r ∈ k.primeFactors, r ^ k.factorization r :=
        Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
      _ = ∏ r ∈ T, r ^ k.factorization r := by
        apply Finset.prod_subset hsub
        intro r _ hr
        have hzero : k.factorization r = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hr
        simp [hzero]
      _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hpEq : p = 127 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hplo hpPr ⊢
  exact source_127_below_4160773_table hi0 hi hj ha hlim hplo hpPr

/-- The simple source of 127 is unique when the exponent of 53 is even. -/
theorem simple_supplier_of_127_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    ∃! p, p ∈ P ∧ 127 ∣ p + 1 ∧ (p = 430783 ∨ 4160773 ≤ p) := by
  have hTwo := no_geometric_divisor_of_odd_period (q := 127) (a := 2)
    (k := m) (t := 7) (by decide) (by decide) (by decide)
  have hOther := no_geometric_divisor_of_odd_period (q := 127) (a := 53 ^ 2)
    (k := e / 2) (t := 63) (by decide) (by decide) (by decide +kernel)
  have hpow : 2 * (e / 2) = e := by omega
  rw [← pow_mul, hpow] at hOther
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h127 (by decide) hTwo hOther
  exact ⟨p, ⟨hp, hd, supplier_127_cutoff_with_16381 hP hzP E h4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch8191
