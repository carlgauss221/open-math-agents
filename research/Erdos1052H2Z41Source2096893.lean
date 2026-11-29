import Erdos1052H2Z41With26407Cap

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem not_prime_of_proper_divisor {p d : ℕ} (h1 : d ≠ 1) (hp : d ≠ p) (hd : d ∣ p) :
    ¬ p.Prime := fun h => ((Nat.dvd_prime h).mp hd).elim h1 hp

private theorem even_supplier_multiplier {q p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq2 : ¬ 2 ∣ q) (hd : q ∣ p + 1) : ∃ t, 0 < t ∧ p + 1 = 2 * q * t := by
  obtain ⟨k, hk⟩ := hd
  have ho := hp.eq_two_or_odd.resolve_left hp2
  have h2 : 2 ∣ p + 1 := by omega
  obtain ⟨t, ht⟩ := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left hq2
  have htpos : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    rw [ht, mul_zero] at hk
    omega
  exact ⟨t, htpos, by rw [hk, ht]; ring⟩

private theorem form_supplier_2096893 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 82)
    (hp : (2 * 2096893 * (2 ^ i * 41 ^ j) - 1).Prime) : False := by
  have hi : i < 7 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  have hj : j < 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp

/-- A simple prime that supplies 2096893 in the 131071 branch is at least 343890451. -/
theorem supplier_bound_2096893_with_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 2096893 ∣ p + 1) : 343890451 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 82 := by clear * - ht hsmall; omega
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_with_131071 hP E hS
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    by_contra hr41
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htlt
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
    have hrS : r ∈ coreWith131071 := by
      by_contra hn
      have := hcut r hrP hn
      omega
    have hrcase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 := by
      simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrS
      omega
    rcases hrcase with rfl | rfl | rfl | rfl
    · rw [h3src p hp hrd] at hd
      norm_num at hd
    · exact h5no p hp hrd
    · rw [F3 7 hr hr2 (by decide) p hp 13 (hS (by decide)) hrd (by decide)] at hd
      norm_num at hd
    · rw [F3 13 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
      norm_num at hd
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  have hpEq : p = 2 * 2096893 * (2 ^ i * 41 ^ j) - 1 := by rw [← htform, ← ht, Nat.add_sub_cancel]
  exact form_supplier_2096893 (htform ▸ htlt) (hpEq ▸ (hP p hp).1)

/-- Any further simple prime is at least 1337863 after adjoining 2096893. -/
theorem additional_prime_bound_after_2096893 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) (h671743 : 671743 ∈ P) (h1048447 : 1048447 ∈ P)
    (h2096893 : 2096893 ∈ P) :
    ∀ p ∈ P, p ∉ insert 2096893 (insert 1048447 (insert 671743 coreWith131071)) → 1337863 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1337862 : ℚ)) *
      ∏ q ∈ insert 2096893 (insert 1048447 (insert 671743 coreWith131071)),
        (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsubset := Finset.insert_subset h2096893
    (Finset.insert_subset h1048447 (Finset.insert_subset h671743 hS))
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsubset hcap p hp hout)

/-- Any simple supplier of the leaf 10747903 is at least 64487417. -/
theorem supplier_bound_10747903 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 10747903 ∣ p + 1) : 64487417 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hp hp2 (by decide) hd
  have htlt : t < 3 := by clear * - ht hsmall; omega
  have hpEq : p = 21495806 * t - 1 := by omega
  rw [hpEq] at hp
  clear * - htpos htlt hp
  interval_cases t
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp

/-- Any simple supplier of the leaf 13770751 is at least 165249011. -/
theorem supplier_bound_13770751 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 13770751 ∣ p + 1) : 165249011 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hp hp2 (by decide) hd
  have htlt : t < 6 := by clear * - ht hsmall; omega
  have hpEq : p = 27541502 * t - 1 := by omega
  rw [hpEq] at hp
  clear * - htpos htlt hp
  interval_cases t
  · exact (not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp

/-- Numerical certificate for the sharpened weights in the missing 4194271 case. -/
theorem cap_certificate_absent_4194271 :
    (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      ((536870912 / 536870911) * (8 / 5) * (8 / 7) * (14 / 13) * (3302 / 3301) *
        (26408 / 26407) * (13520384 / 13520382) * (128 / 127) *
        (8192 / 8191) * (1048448 / 1048447) * (2096894 / 2096893) *
        (343890452 / 343890450) * (131072 / 131071) * (67108352 / 67108350) *
        (85983232 / 85983230) * (55083008 / 55083006) * (70575104 / 70575102) *
        (180848704 / 180848702) * (115856201 / 115856198) *
        (164 / 163) * (1304 / 1303) * (166784 / 166783) * (12341942 / 12341940) *
        (3362 / 3361) * (141108224 / 141108222) * (671744 / 671743) *
        (1762653632 / 1762653630) * (10747904 / 10747903) * (64487418 / 64487416) *
        (13770752 / 13770751) * (165249012 / 165249010) * (90424352 / 90424350)) < 2 := by
  norm_num

private theorem pow_eq_by_split2096893 {i j k : ℕ} {a x y r : ZMod 2096893}
    (hi : i = j + k) (hj : a ^ j = x) (hk : a ^ k = y) (hxy : x * y = r) : a ^ i = r := by
  rw [hi, pow_add, hj, hk, hxy]

private theorem no_two_root_2096893 {m : ℕ} (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) :
    ¬ 2096893 ∣ 2 ^ m + 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hPow1 : (2 : ZMod 2096893) ^ (1 : ℕ) = 2 := by decide
  have hPow2 : (2 : ZMod 2096893) ^ (2 : ℕ) = 4 := by
    exact pow_eq_by_split2096893 (by decide) hPow1 hPow1 (by decide)
  have hPow4 : (2 : ZMod 2096893) ^ (4 : ℕ) = 16 := by
    exact pow_eq_by_split2096893 (by decide) hPow2 hPow2 (by decide)
  have hPow8 : (2 : ZMod 2096893) ^ (8 : ℕ) = 256 := by
    exact pow_eq_by_split2096893 (by decide) hPow4 hPow4 (by decide)
  have hPow16 : (2 : ZMod 2096893) ^ (16 : ℕ) = 65536 := by
    exact pow_eq_by_split2096893 (by decide) hPow8 hPow8 (by decide)
  have hPow32 : (2 : ZMod 2096893) ^ (32 : ℕ) = 530432 := by
    exact pow_eq_by_split2096893 (by decide) hPow16 hPow16 (by decide)
  have hPow64 : (2 : ZMod 2096893) ^ (64 : ℕ) = 1197670 := by
    exact pow_eq_by_split2096893 (by decide) hPow32 hPow32 (by decide)
  have hPow128 : (2 : ZMod 2096893) ^ (128 : ℕ) = 221962 := by
    exact pow_eq_by_split2096893 (by decide) hPow64 hPow64 (by decide)
  have hPow256 : (2 : ZMod 2096893) ^ (256 : ℕ) = 628409 := by
    exact pow_eq_by_split2096893 (by decide) hPow128 hPow128 (by decide)
  have hPow512 : (2 : ZMod 2096893) ^ (512 : ℕ) = 497056 := by
    exact pow_eq_by_split2096893 (by decide) hPow256 hPow256 (by decide)
  have hPow1024 : (2 : ZMod 2096893) ^ (1024 : ℕ) = 346304 := by
    exact pow_eq_by_split2096893 (by decide) hPow512 hPow512 (by decide)
  have hPow2048 : (2 : ZMod 2096893) ^ (2048 : ℕ) = 955960 := by
    exact pow_eq_by_split2096893 (by decide) hPow1024 hPow1024 (by decide)
  have hPow4096 : (2 : ZMod 2096893) ^ (4096 : ℕ) = 1912 := by
    exact pow_eq_by_split2096893 (by decide) hPow2048 hPow2048 (by decide)
  have hPow8192 : (2 : ZMod 2096893) ^ (8192 : ℕ) = 1558851 := by
    exact pow_eq_by_split2096893 (by decide) hPow4096 hPow4096 (by decide)
  have hPow16384 : (2 : ZMod 2096893) ^ (16384 : ℕ) = 533756 := by
    exact pow_eq_by_split2096893 (by decide) hPow8192 hPow8192 (by decide)
  have hPow32768 : (2 : ZMod 2096893) ^ (32768 : ℕ) = 1100091 := by
    exact pow_eq_by_split2096893 (by decide) hPow16384 hPow16384 (by decide)
  have hPow65536 : (2 : ZMod 2096893) ^ (65536 : ℕ) = 1479154 := by
    exact pow_eq_by_split2096893 (by decide) hPow32768 hPow32768 (by decide)
  have hPow131072 : (2 : ZMod 2096893) ^ (131072 : ℕ) = 496409 := by
    exact pow_eq_by_split2096893 (by decide) hPow65536 hPow65536 (by decide)
  have hPow262144 : (2 : ZMod 2096893) ^ (262144 : ℕ) = 1320600 := by
    exact pow_eq_by_split2096893 (by decide) hPow131072 hPow131072 (by decide)
  have hPow36 : (2 : ZMod 2096893) ^ (36 : ℕ) = 99340 := by
    exact pow_eq_by_split2096893 (by decide) hPow4 hPow32 (by decide)
  have hPow548 : (2 : ZMod 2096893) ^ (548 : ℕ) = 2003569 := by
    exact pow_eq_by_split2096893 (by decide) hPow36 hPow512 (by decide)
  have hPow4644 : (2 : ZMod 2096893) ^ (4644 : ℕ) = 1897310 := by
    exact pow_eq_by_split2096893 (by decide) hPow548 hPow4096 (by decide)
  have hPow37412 : (2 : ZMod 2096893) ^ (37412 : ℕ) = 2010191 := by
    exact pow_eq_by_split2096893 (by decide) hPow4644 hPow32768 (by decide)
  have hPow299556 : (2 : ZMod 2096893) ^ (299556 : ℕ) = 84172 := by
    exact pow_eq_by_split2096893 (by decide) hPow37412 hPow262144 (by decide)
  have hc : ((2 : ZMod 2096893) ^ (299556 : ℕ)) ^ (7 : ℕ) = 1 := by
    rw [hPow299556]
    decide
  have hn : (2 : ZMod 2096893) ^ (299556 : ℕ) ≠ 1 := by
    rw [hPow299556]
    decide
  have horder := orderOf_eq_prime hc hn
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 2096893).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 2096893) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : ((2 : ZMod 2096893) ^ (299556 : ℕ)) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg,
      (show Even (299556 : ℕ) from ⟨149778, rfl⟩).neg_pow, one_pow]
  have h7 := orderOf_dvd_of_pow_eq_one hh
  rw [horder] at h7
  exact hm28 (by omega)

private theorem no_fortyone_root_2096893 {e : ℕ} (hp : Nat.Prime 2096893) (he : 32 ∣ e) :
    ¬ 2096893 ∣ 1 + 41 ^ e := by
  have h41ne : (41 : ZMod 2096893) ≠ 0 := by decide
  have hnegne : (-1 : ZMod 2096893) ≠ 1 := by decide
  let _ : Fact (Nat.Prime 2096893) := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  have hunit : (41 : ZMod 2096893) ^ (2096892 : ℕ) = 1 :=
    ZMod.pow_card_sub_one_eq_one h41ne
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 41 ^ (32 * k)) 2096893).mpr hd
  push_cast at hz
  rw [add_comm] at hz
  have hneg : (41 : ZMod 2096893) ^ (32 * k) = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : ((41 : ZMod 2096893) ^ (32 * k)) ^ (524223 : ℕ) = 1 := by
    rw [← pow_mul, show (32 * k) * 524223 = 2096892 * (8 * k) by omega, pow_mul, hunit, one_pow]
  rw [hneg, (show Odd (524223 : ℕ) from ⟨262111, rfl⟩).neg_pow, one_pow] at hh
  exact hnegne hh

/-- Under the modulus-28 exclusion, 2096893 has a unique simple source of at least 343890451. -/
theorem source_of_2096893_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e)
    (hS : coreWith131071 ⊆ P) (hq : 2096893 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 2096893 ∣ p + 1 ∧ 343890451 ≤ p := by
  have hc := (hP 2096893 hq).1
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hcd hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hcd (by norm_num)).mp (hcd.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hd : 2096893 ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hleft : ¬ 2096893 ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim (no_two_root_2096893 hm4 hm28) (no_fortyone_root_2096893 hc he)
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp
    ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hdiv, supplier_bound_2096893_with_131071 hP E hm4 hS hp hdiv⟩,
    fun r hr => F3 2096893 hc (by decide) (by decide) r hr.1 p hp hr.2.1 hdiv⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- In the large branch without 524287, 4194271 divides n. -/
theorem divisor_4194271_without_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hn524287 : ¬ 524287 ∣ n) : 4194271 ∣ n := by
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 := divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun heq => hp41 (Finset.mem_singleton.mp heq)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have hedvd : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hedvd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have h163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have hn2131' : 2131 ∉ P := fun hp => hn2131 (dvd_of_mem 2131 hp)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h131071 := mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071
  exact dvd_of_mem _ (requires_4194271_without_524287 hP hzP E h4
    (Nat.succ_le_of_lt ha) he32 hedvd h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071
    (fun hp => hn524287 (dvd_of_mem _ hp))
    (fun hCore _ hp hd => supplier_bound_2096893_with_131071 hP E h4 hCore hp hd)
    (fun p hp hd => supplier_bound_10747903 (hP p hp).1 (hP p hp).2 hd)
    (fun p hp hd => supplier_bound_13770751 (hP p hp).1 (hP p hp).2 hd))


/-- Once 4194271 also divides, every other simple prime is at least 1964481. -/
theorem additional_prime_bound_after_4194271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) (h671743 : 671743 ∈ P) (h1048447 : 1048447 ∈ P)
    (h2096893 : 2096893 ∈ P) (h4194271 : 4194271 ∈ P) :
    ∀ p ∈ P, p ∉ insert 4194271 (insert 2096893 (insert 1048447 (insert 671743 coreWith131071))) →
      1964481 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1964480 : ℚ)) *
      ∏ q ∈ insert 4194271 (insert 2096893 (insert 1048447 (insert 671743 coreWith131071))),
        (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsubset := Finset.insert_subset h4194271
    (Finset.insert_subset h2096893 (Finset.insert_subset h1048447 (Finset.insert_subset h671743 hS)))
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsubset hcap p hp hout)

end OMA.Erdos1052Z41With26407
