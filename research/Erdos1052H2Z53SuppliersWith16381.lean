import Erdos1052H2Z53Without6781
import Erdos1052H2Z53Source53887
import Erdos1052H2Z53Source107773
import Erdos1052H2Z53Source176383
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)

open private small_107773_supplier_table no_107773_from_two no_107773_from_53
  from Erdos1052H2Z53Source107773
open private not_dvd_even_power_add_one_176383 from Erdos1052H2Z53Source176383

private def cofactorPrimes : Finset ℕ := {2, 53, 13, 127}

private theorem small_cofactor_support {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (hp : p ∈ P)
    (hq : 107773 ≤ q) (hk : p + 1 = q * k) (hkEven : 2 ∣ k) (hlim : k < 5618) :
    k.primeFactors ⊆ cofactorPrimes := by
  have hkpos : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  have hpBig := hq.trans (Nat.le_of_dvd (Nat.succ_pos p) (show q ∣ p + 1 from ⟨k, hk⟩))
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E h4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E h4 hm he
  intro r hr
  by_contra hn
  obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
  have hr2 : r ≠ 2 := fun h => hn (by simp [cofactorPrimes, h])
  have hr53 : r ≠ 53 := fun h => hn (by simp [cofactorPrimes, h])
  have hr13 : r ≠ 13 := fun h => hn (by simp [cofactorPrimes, h])
  have hr127 : r ≠ 127 := fun h => hn (by simp [cofactorPrimes, h])
  have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left q
  have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
  have hrSmall := Nat.le_of_dvd hkpos h2r
  have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
  have hrCore : r ∈ core8191 := by
    by_contra hrNoCore
    have hcut := (cutoffs_8191 hP hzP E h4 hm he h127 h421 h3391 h8191).1 r hrP hrNoCore
    clear * - hcut hrSmall hlim
    omega
  have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 211 ∨ r = 421 := by
    simp only [core8191, Finset.mem_insert, Finset.mem_singleton] at hrCore
    clear * - hrCore hr13 hr127 hrSmall hlim
    omega
  have known_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1) (hsSmall : s + 1 < 107773) :
      False := by
    have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
    clear * - heq hpBig hsSmall
    omega
  rcases hrCase with rfl | rfl | rfl | rfl | rfl
  · have heq := h3src p hp hrd
    clear * - heq hpBig
    omega
  · exact h5no p hp hrd
  · exact known_supplier h13 (by decide) (by decide)
  · exact known_supplier h421 (by decide) (by decide)
  · exact known_supplier h53887 (by decide) (by decide)

private theorem small_cofactor_factorization {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (hp : p ∈ P)
    (hq : 107773 ≤ q) (hq2 : ¬ 2 ∣ q) (hk : p + 1 = q * k) (hlim : k < 5618) :
    let i := k.factorization 2
    let j := k.factorization 53
    let a := k.factorization 13
    let b := k.factorization 127
    1 ≤ i ∧ i ≤ 12 ∧ j ≤ 2 ∧ a ≤ 1 ∧ b ≤ 1 ∧ k = 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b := by
  have hkpos : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hq2
  have hsub := small_cofactor_support hP hzP E h4 hm he h127 h421 h3391 h8191
    h53887 hp hq hk hkEven hlim
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hfacOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) :
      k.factorization r ≤ 1 := by
    by_contra! h
    have hpow := (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (Nat.succ_le_of_lt h)
    exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp
      (hk.symm ▸ (show r * r ∣ k from by simpa only [pow_two] using hpow).mul_left q)
  have hi0 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 12 := by
    by_contra! h
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (Nat.succ_le_of_lt h)
    exact (Nat.not_le.mpr hlim) ((by decide : 5618 ≤ 2 ^ 13).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! h
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (Nat.succ_le_of_lt h)
    exact (Nat.not_le.mpr hlim) ((by decide : 5618 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkpos hpow))
  refine ⟨hi0, hi, hj, hfacOne (by norm_num) (by decide) (by decide),
    hfacOne (by norm_num) (by decide) (by decide), ?_⟩
  calc
    k = ∏ r ∈ k.primeFactors, r ^ k.factorization r :=
      Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
    _ = ∏ r ∈ cofactorPrimes, r ^ k.factorization r := by
      apply Finset.prod_subset hsub
      intro r _ hr
      have hzero : k.factorization r = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hr
      simp [hzero]
    _ = _ := by norm_num [cofactorPrimes, Finset.prod_insert, Finset.prod_singleton, mul_assoc]

/-- The small cofactor check for a source of 107773 with 8191 and 53887 present. -/
theorem supplier_107773_cutoff_with_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (hp : p ∈ P) (hd : 107773 ∣ p + 1) :
    p = 2802097 ∨ 605468713 ≤ p := by
  by_cases hfar : 605468713 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 5618 := by clear * - hk hfar; omega
  obtain ⟨hi0, hi, hj, ha, hb, hform⟩ := small_cofactor_factorization hP hzP E h4 hm he
    h127 h421 h3391 h8191 h53887 hp (by decide : 107773 ≤ 107773) (by decide) hk hlim
  have hpEq : p = 107773 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPr ⊢
  exact small_107773_supplier_table hi0 hi hj ha hb hlim hpPr

private theorem no_prime_176383_small_cofactor {i j b : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 12) (hj : j ≤ 2) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ b < 1016)
    (hp : (176383 * (2 ^ i * 53 ^ j * 127 ^ b) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j <;> interval_cases b
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 1093) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp

/-- With 176383 present, every simple source of it is at least 179205127. -/
theorem supplier_176383_ge_179205127_with_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (h176383 : 176383 ∈ P) (hp : p ∈ P)
    (hd : 176383 ∣ p + 1) : 179205127 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 1016 := by clear * - hk hsmall; omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 : ¬ 13 ∣ k := by
    intro hk13
    have hpd : 13 ∣ p + 1 := hk.symm ▸ hk13.mul_left 176383
    have hEq := F3 13 (by norm_num) (by decide) (by decide) p hp 176383 h176383 hpd (by decide)
    have hq : 176383 ∣ p + 1 := ⟨k, hk⟩
    rw [hEq] at hq
    exact (by decide : ¬ 176383 ∣ (176384 : ℕ)) hq
  obtain ⟨hi0, hi, hj, _, hb, hform⟩ := small_cofactor_factorization hP hzP E h4 hm he
    h127 h421 h3391 h8191 h53887 hp (by decide : 107773 ≤ 176383) (by decide) hk
    (hlim.trans (by decide))
  rw [Nat.factorization_eq_zero_of_not_dvd h13, pow_zero, mul_one] at hform
  have hpEq : p = 176383 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPr
  exact no_prime_176383_small_cofactor hi0 hi hj hb hlim hpPr

/-- With the modulo 28 exclusion, 107773 has a unique simple source in this branch. -/
theorem simple_supplier_of_107773_with_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h28 : m % 28 ≠ 14)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (h107773 : 107773 ∈ P) :
    ∃! p, p ∈ P ∧ 107773 ∣ p + 1 ∧ (p = 2802097 ∨ 605468713 ≤ p) := by
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ :=
    supply_of_balance hP E h107773 (by decide) (no_107773_from_two h4 h28) no_107773_from_53
  exact ⟨p, ⟨hp, hd, supplier_107773_cutoff_with_8191 hP hzP E h4 hm he
      h127 h421 h3391 h8191 h53887 hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

/-- When 176383 occurs, it supplies 13 and excludes the small source of 107773. -/
theorem simple_supplier_of_107773_with_8191_and_176383 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h28 : m % 28 ≠ 14)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (h107773 : 107773 ∈ P) (h176383 : 176383 ∈ P) :
    ∃! p, p ∈ P ∧ 107773 ∣ p + 1 ∧ 605468713 ≤ p := by
  obtain ⟨p, ⟨hp, hd, hbound⟩, hu⟩ := simple_supplier_of_107773_with_8191
    hP hzP E h4 hm he h28 h127 h421 h3391 h8191 h53887 h107773
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hfar := hbound.resolve_left (fun h => by
    have h13 : 13 ∣ p + 1 := by rw [h]; decide
    have heq := F3 13 (by norm_num) (by decide) (by decide) p hp 176383 h176383 h13 (by decide)
    clear * - h heq
    omega)
  exact ⟨p, ⟨hp, hd, hfar⟩, fun r hr => hu r ⟨hr.1, hr.2.1, Or.inr hr.2.2⟩⟩

/-- For even e, 176383 requires a unique simple source at least 179205127. -/
theorem simple_supplier_of_176383_with_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h53887 : 53887 ∈ P) (h176383 : 176383 ∈ P) :
    ∃! p, p ∈ P ∧ 176383 ∣ p + 1 ∧ 179205127 ≤ p := by
  have hq := (hP 176383 h176383).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h176383 (by decide)
    (not_dvd_even_power_add_one_176383 hq (by omega)) (not_dvd_even_power_add_one_176383 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_176383_ge_179205127_with_8191 hP hzP E h4 hm he
      h127 h421 h3391 h8191 h53887 h176383 hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch8191
