import Erdos1052H2Z53With6781

/-!
# The source of 107773 in the Erdős 1052 H2 case z = 53

The exclusion modulo 28 prevents a geometric source of 107773.
The other geometric sum is excluded by the odd order of 53.
-/

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators

private theorem zpow_eq_one {a d q : ℕ} (h : a ^ d % q = 1 % q) :
    (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem no_107773_from_two {m : ℕ} (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) :
    ¬ 107773 ∣ 2 ^ m + 1 := by
  intro hd
  have hnegzero := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ m + 1) 107773).mpr hd
  push_cast at hnegzero
  have hn : (2 : ZMod 107773) ^ m = -1 := eq_neg_of_add_eq_zero_left hnegzero
  have hsubgroup : ((2 : ZMod 107773) ^ 15396) ^ 7 = 1 := by
    rw [← pow_mul]
    exact zpow_eq_one (a := 2) (by
      rw [pow_mul, Nat.pow_mod]
      decide +kernel)
  have hnontriv : (2 : ZMod 107773) ^ 15396 ≠ 1 := by
    intro heq
    exact (by decide +kernel : (2 : ℕ) ^ 15396 % 107773 ≠ 1 % 107773)
      ((ZMod.natCast_eq_natCast_iff' ((2 : ℕ) ^ 15396) 1 107773).mp
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using heq))
  let primeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have horder : orderOf ((2 : ZMod 107773) ^ 15396) = 7 :=
    orderOf_eq_prime hsubgroup hnontriv
  have hone : ((2 : ZMod 107773) ^ 15396) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hn, (by decide : Even (15396 : ℕ)).neg_pow, one_pow]
  have h7 : 7 ∣ m := horder ▸ orderOf_dvd_iff_pow_eq_one.mpr hone
  omega

private theorem no_107773_from_53 {e : ℕ} : ¬ 107773 ∣ 53 ^ e + 1 := by
  intro hd
  have hnegzero := (ZMod.natCast_eq_zero_iff ((53 : ℕ) ^ e + 1) 107773).mpr hd
  push_cast at hnegzero
  have hn : (53 : ZMod 107773) ^ e = -1 := eq_neg_of_add_eq_zero_left hnegzero
  have hperiod : (53 : ZMod 107773) ^ 26943 = 1 := zpow_eq_one (a := 53) (by
    rw [show (26943 : ℕ) = 3849 * 7 by decide, pow_mul, Nat.pow_mod]
    decide +kernel)
  have h1 : (((53 : ZMod 107773) ^ e) ^ 26943) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hperiod, one_pow]
  rw [hn, neg_one_pow_eq_pow_mod_two, (show 26943 % 2 = 1 by decide), pow_one] at h1
  exact (by decide : (-1 : ZMod 107773) ≠ 1) h1

/-- For the H2 branch containing 3391 and 6781, if 3 divides the half
exponent and 107773 occurs, a simple prime at least 6897471 supplies
107773 under the modulo 28 exclusion. -/
theorem simple_supplier_of_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hm28 : m % 28 ≠ 14) (hq : 107773 ∈ P) :
    ∃ p ∈ P, 107773 ∣ p + 1 ∧ 6897471 ≤ p := by
  have hqPrime := (hP 107773 hq).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  obtain hgeom | hprod := hqPrime.dvd_mul.mp hprod
  · obtain htwo | h53 := hqPrime.dvd_mul.mp hgeom
    · exact (no_107773_from_two hm4 hm28 htwo).elim
    · exact (no_107773_from_53 (by simpa only [Nat.add_comm] using h53 : 107773 ∣ 53 ^ e + 1)).elim
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hqPrime.prime _).mp hprod
    exact ⟨p, hp, hd, (supplier_53887_and_107773_cutoffs hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 hp).2 hd⟩


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

def coreWith107773 : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 53887, 107773}

theorem core_with_107773_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h107773 : 107773 ∈ P) : coreWith107773 ⊆ P := by
  have hz : Nat.Prime 53 := by decide
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by decide) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781
  have h53887 := F1 53887 (by norm_num) (by decide) (by decide) 107773 h107773 (by decide)
  intro p hp
  simp only [coreWith107773, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

/-- Outside the twelve forced simple primes, every simple prime is at least 60491. -/
theorem additional_prime_bound_with_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : coreWith107773 ⊆ P) : ∀ p ∈ P, p ∉ coreWith107773 → 60491 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (60490 : ℚ)) *
      ∏ p ∈ coreWith107773, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith107773, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by decide) E hS hcut p hp hn)

private theorem small_107773_supplier_table {i j a b : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ 12) (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b < 5618)
    (hp : (107773 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1).Prime) :
    107773 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 = 2802097 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hp
  all_goals decide

/-- A simple supplier of 107773 is either 2802097 or at least 605468713. -/
theorem supplier_107773_cutoff_of_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (h4 : m % 4 = 2) (hS : coreWith107773 ⊆ P)
    (hp : p ∈ P) (hd : 107773 ∣ p + 1) : p = 2802097 ∨ 605468713 ≤ p := by
  by_cases hlarge : 605468713 ≤ p
  · exact Or.inr hlarge
  left
  have hpBig := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 5618 := by clear * - hk hlarge; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega)
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by decide
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E h4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  let T : Finset ℕ := {2, 53, 13, 127}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hr127 : r ≠ 127 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 107773
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ coreWith107773 := by
      by_contra hnCore
      have hcut := additional_prime_bound_with_107773 hP E hS r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 211 ∨ r = 421 := by
      simp only [coreWith107773, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hr127 hrSmall hlim
      omega
    have known_supplier {s : ℕ} (hs : s ∈ coreWith107773) (hsd : r ∣ s + 1)
        (hsSmall : s < 107772) : False := by
      have hEq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hS hs) hrd hsd
      clear * - hEq hpBig hsSmall
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl
    · have hEq := h3src p hp hrd
      clear * - hEq hpBig
      omega
    · exact h5no p hp hrd
    · exact known_supplier (s := 13) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 421) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 53887) (by decide) (by decide) (by decide)
  have hfacOne (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization q by omega)
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
      (hk.symm ▸ (show q * q ∣ k from by simpa only [pow_two] using hpow).mul_left 107773)
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 12 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 13 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 5618 ≤ 2 ^ 13).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 3 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 5618 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkpos hpow))
  have ha := hfacOne 13 (by decide) (by decide) (by decide)
  have hb := hfacOne 127 (by decide) (by decide) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127 := by
    calc
      k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
      _ = ∏ q ∈ T, q ^ k.factorization q := by
        apply Finset.prod_subset hsub
        intro q _ hq
        have hq0 : k.factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hq
        simp [hq0]
      _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hpEq : p = 107773 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime ⊢
  exact small_107773_supplier_table hi1 hi hj ha hb hlim hpPrime

/-- The prime 107773 has a unique simple supplier in this branch. -/
theorem unique_simple_supplier_of_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (hS : coreWith107773 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 107773 ∣ p + 1 ∧ (p = 2802097 ∨ 605468713 ≤ p) := by
  have hq : 107773 ∈ P := hS (by decide)
  have hqPr := (hP 107773 hq).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  obtain hgeom | hprod := hqPr.dvd_mul.mp hprod
  · exact (hqPr.dvd_mul.mp hgeom).elim
      (fun h => (no_107773_from_two h4 hm28 h).elim)
      (fun h => (no_107773_from_53 (by simpa only [Nat.add_comm] using h)).elim)
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hqPr.prime _).mp hprod
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    exact ⟨p, ⟨hp, hd, supplier_107773_cutoff_of_core hP E h4 hS hp hd⟩, fun r hr =>
      F3 107773 hqPr (by decide) (by decide) r hr.1 p hp hr.2.1 hd⟩

/-- The small supplier of 107773 excludes divisibility of the half exponent by 3. -/
theorem three_not_dvd_half_of_mem_2802097 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hp : 2802097 ∈ P) : ¬ 3 ∣ m / 2 :=
  OMA.Erdos1052Z53With421.BranchAbundanceLower.three_not_dvd_half_of_supplier_13
    hP E h4 hp (by decide)


/-- The forced primes contribute 40 factors of two through their successors. -/
theorem exponent_ge_42_with_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith107773 ⊆ P) : 42 ≤ m := by
  have hdivS : 2 ^ 40 ∣ ∏ p ∈ coreWith107773, (p + 1) := by
    norm_num [coreWith107773, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (40 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 40) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (40 + 1)
  have hpower : 2 ^ (40 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

private theorem pow_add_one_dvd_of_index_with_107773 {m d : ℕ} (hm : m % 4 = 2)
    (hd : d ∣ m / 2) : 4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

private def excludedIndicesWith107773 : Finset ℕ :=
  {5, 7, 9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149}

/-- If any of these indices divides m/2, its prime chain leaves the allowed core below 60491. -/
theorem excluded_indices_with_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith107773 ⊆ P) :
    ∀ d ∈ excludedIndicesWith107773, ¬ d ∣ m / 2 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_with_107773 hP E hS
  have root_mem (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 hp53 (hdp.trans (pow_add_one_dvd_of_index_with_107773 hm4 hd))
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hout : p ∉ coreWith107773) (hlt : p < 60491) : ¬ d ∣ m / 2 :=
    fun hd => (not_lt_of_ge (hcut p (root_mem d p hp hp2 hp53 hdp hd) hout)) hlt
  intro d hd
  simp only [excludedIndicesWith107773, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 5 41 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 7 29 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 9 37 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 11 397 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 13 157 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 17 137 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 19 229 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 23 277 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root_mem 29 107367629 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := F1 8501 (by norm_num) (by decide) (by decide) 107367629 hp0 (by decide)
    exact (by decide : ¬ 60491 ≤ 8501) (hcut 8501 hp1 (by decide))
  · exact forbid 31 5581 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 37 149 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 41 10169 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 43 173 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 47 3761 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root_mem 53 15358129 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := F1 1535813 (by norm_num) (by decide) (by decide) 15358129 hp0 (by decide)
    have hp2 := F1 17 (by norm_num) (by decide) (by decide) 1535813 hp1 (by decide)
    exact (by decide : ¬ 60491 ≤ 17) (hcut 17 hp2 (by decide))
  · exact forbid 59 1181 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 61 733 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 67 269 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 71 569 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 73 293 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 79 317 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 83 997 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 89 1069 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 97 389 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 101 809 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 103 41201 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 107 857 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 109 5669 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 113 58309 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 127 509 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root_mem 131 642811237 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := F1 10937 (by norm_num) (by decide) (by decide) 642811237 hp0 (by decide)
    exact (by decide : ¬ 60491 ≤ 10937) (hcut 10937 hp1 (by decide))
  · intro hd
    have hp0 := root_mem 137 189061 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := F1 94531 (by norm_num) (by decide) (by decide) 189061 hp0 (by decide)
    have hp2 := F1 23633 (by norm_num) (by decide) (by decide) 94531 hp1 (by decide)
    exact (by decide : ¬ 60491 ≤ 23633) (hcut 23633 hp2 (by decide))
  · exact forbid 139 557 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 149 1789 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The forced core excludes all odd half exponents from 21 through 149. -/
theorem exponent_ge_302_with_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith107773 ⊆ P) : 302 ≤ m := by
  have hlo := exponent_ge_42_with_107773 hP E hm4 hS
  by_contra! hsmall
  have cover : ∀ j : Fin 151, 21 ≤ (j : ℕ) → (j : ℕ) % 2 = 1 →
      ∃ d ∈ excludedIndicesWith107773, d ∣ (j : ℕ) := by decide
  obtain ⟨d, hd, hdvd⟩ := cover ⟨m / 2, by omega⟩
    (show 21 ≤ m / 2 from by omega) (show (m / 2) % 2 = 1 from by omega)
  exact excluded_indices_with_107773 hP E hm4 hS d hd hdvd

/-- Bounds for the half-exponent branch with 107773 present, stated for n. -/
theorem large_h2_107773_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (h28 : padicValNat 2 n % 28 ≠ 14)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd107773 : 107773 ∣ n) :
    302 ≤ padicValNat 2 n ∧
      ∃! p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ n ∧ 107773 ∣ p + 1 ∧
        (p = 2802097 ∨ 605468713 ≤ p) ∧ (p = 2802097 → ¬ 3 ∣ padicValNat 2 n / 2) := by
  have hz : Nat.Prime 53 := by decide
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h107773 := mem_of_dvd 107773 (by norm_num) (by decide) (by decide) hd107773
  have hC := core_with_107773_subset hP hzP E h4 (Nat.succ_le_of_lt ha) he4
    h127 h421 h3391 h6781 h107773
  refine ⟨exponent_ge_302_with_107773 hP E h4 hC, ?_⟩
  obtain ⟨p, ⟨hp, hd, hb⟩, huniq⟩ := unique_simple_supplier_of_107773 hP E h4 h28 hC
  refine ⟨p, ⟨(hP p hp).1, (hP p hp).2, fun heq => hzP (heq ▸ hp),
    dvd_of_mem p hp, hd, hb, ?_⟩, ?_⟩
  · intro hsmall
    exact three_not_dvd_half_of_mem_2802097 hP E h4 (hsmall ▸ hp)
  · intro q hq
    exact huniq q ⟨mem_of_dvd q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1, hq.2.2.2.2.1,
      hq.2.2.2.2.2.1⟩

private theorem no_2802097_of_odd_period {a k t : ℕ} (ht : Odd t)
    (hperiod : (a : ZMod 2802097) ^ t = 1) : ¬ 2802097 ∣ a ^ k + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 2802097).mpr hd
  push_cast at hz
  have hneg : (a : ZMod 2802097) ^ k = -1 := eq_neg_of_add_eq_zero_left hz
  have hone : (((a : ZMod 2802097) ^ k) ^ t) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hperiod, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hone
  exact (by decide : (-1 : ZMod 2802097) ≠ 1) hone

private theorem no_2802097_from_two {m : ℕ} (hm : m % 4 = 2) :
    ¬ 2802097 ∣ 2 ^ m + 1 := by
  have heq : 2 * (m / 2) = m := by omega
  have hperiod : (4 : ZMod 2802097) ^ 175131 = 1 := zpow_eq_one (a := 4) (by
    rw [show (175131 : ℕ) = 99 * 1769 by decide, pow_mul, Nat.pow_mod]
    decide +kernel)
  have h := no_2802097_of_odd_period (k := m / 2) (by decide) hperiod
  change ¬ 2802097 ∣ (2 ^ 2) ^ (m / 2) + 1 at h
  rwa [← pow_mul, heq] at h

private theorem no_2802097_from_53 {e : ℕ} (he : e % 32 = 0) :
    ¬ 2802097 ∣ 53 ^ e + 1 := by
  have heq : 32 * (e / 32) = e := by omega
  have hperiod : ((53 ^ 32 : ℕ) : ZMod 2802097) ^ 175131 = 1 :=
    zpow_eq_one (a := 53 ^ 32) (by
      rw [show (175131 : ℕ) = 99 * 1769 by decide, pow_mul, Nat.pow_mod]
      decide +kernel)
  have h := no_2802097_of_odd_period (k := e / 32) (by decide) hperiod
  rwa [← pow_mul, heq] at h

/-- In the small-supplier case the prime 176383 is absent. -/
theorem not_mem_176383_of_mem_2802097 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (h280 : 2802097 ∈ P) : 176383 ∉ P := by
  intro h176
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  exact (by decide : ¬ (176383 : ℕ) = 2802097)
    (F3 13 (by decide) (by decide) (by decide) 176383 h176 2802097 h280 (by decide) (by decide))

private theorem no_small_supplier_of_2802097 {k : ℕ}
    (hk : 0 < k) (hk32 : k < 32) (heven : 2 ∣ k) (h13 : ¬ 13 ∣ k)
    (hp : (2802097 * k - 1).Prime) : False := by
  interval_cases k
  all_goals norm_num at heven
  all_goals norm_num at h13
  all_goals norm_num at hp

/-- The small supplier of 107773 must in turn have a unique simple supplier
at least 89667103. -/
theorem simple_supplier_of_2802097 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : e % 32 = 0) (h280 : 2802097 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 2802097 ∣ p + 1 ∧ 89667103 ≤ p := by
  have hqPr := (hP 2802097 h280).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h280).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  obtain hgeom | hprod := hqPr.dvd_mul.mp hprod
  · exact (hqPr.dvd_mul.mp hgeom).elim
      (fun h => (no_2802097_from_two hm4 h).elim)
      (fun h => (no_2802097_from_53 he (by simpa only [Nat.add_comm] using h)).elim)
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hqPr.prime _).mp hprod
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    refine ⟨p, ⟨hp, hd, ?_⟩, fun r hr => F3 2802097 hqPr (by decide) (by decide) r hr.1 p hp hr.2.1 hd⟩
    by_contra! hsmall
    obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := by clear * - hk; omega
    have hk32 : k < 32 := by clear * - hk hsmall; omega
    have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
    have htwo : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
      have ho := Nat.odd_iff.mp hodd
      clear * - ho
      omega)
    have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
    have hk13 : ¬ 13 ∣ k := by
      intro hd13
      have hp13 : 13 ∣ p + 1 := hk.symm ▸ hd13.mul_left 2802097
      have hEq := F3 13 (by decide) (by decide) (by decide) p hp 2802097 h280 hp13 (by decide)
      have hdP : 2802097 ∣ p + 1 := ⟨k, hk⟩
      rw [hEq] at hdP
      exact (by decide : ¬ 2802097 ∣ (2802097 : ℕ) + 1) hdP
    have hpEq : p = 2802097 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
    exact no_small_supplier_of_2802097 hk0 hk32 hkEven hk13 (hpEq ▸ (hP p hp).1)


/-- The forced next divisor of an integer containing 2802097 is at least 89667103. -/
theorem next_divisor_of_2802097 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (hd280 : 2802097 ∣ n) :
    (¬ 176383 ∣ n) ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2802097 ∣ p + 1 ∧ 89667103 ≤ p := by
  have hz : Nat.Prime 53 := by decide
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h280 := mem_of_dvd 2802097 (by norm_num) (by decide) (by decide) hd280
  refine ⟨fun hd176 => not_mem_176383_of_mem_2802097 hP E h280
    (mem_of_dvd 176383 (by norm_num) (by decide) (by decide) hd176), ?_⟩
  obtain ⟨p, ⟨hp, hpdiv, hb⟩, _⟩ := simple_supplier_of_2802097 hP E h4 he h280
  exact ⟨p, (hP p hp).1,
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1, hpdiv, hb⟩

end OMA.Erdos1052Z53With421.Branch6781
