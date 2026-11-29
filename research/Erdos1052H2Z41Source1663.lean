import Mathlib.FieldTheory.Finite.Basic
import Erdos1052H2Z41Source1303

/-!
# A source of 1663 in the large H2 case z = 41

The orders of 2 and 41 modulo 1663 are odd, so a simple prime must
supply 1663. The balance and a finite check bound that source.
-/

namespace OMA.Erdos1052Z41Source1663

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option exponentiation.threshold 1024 in
private theorem no_root {a j : ℕ} (ha : (a : ZMod 1663) ^ (831 : ℕ) = 1) :
    ¬ 1663 ∣ a ^ j + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (a ^ j + 1) 1663).mpr hd
  push_cast at hz
  have hneg : (a : ZMod 1663) ^ j = -1 := eq_neg_of_add_eq_zero_left hz
  have h : ((a : ZMod 1663) ^ j) ^ (831 : ℕ) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
  rw [hneg] at h
  exact (by decide : (-1 : ZMod 1663) ^ (831 : ℕ) ≠ 1) h

private theorem unique_source {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P) (hq41 : q ≠ 41) (hm : ¬ q ∣ 2 ^ m + 1) (he : ¬ q ∣ 1 + 41 ^ e) :
    ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨hc, hq2⟩ := hP q hq
  have hd : q ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hleft : ¬ q ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim hm he
  obtain ⟨p, hp, hpdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hpdiv⟩,
    fun r hr => F3 q hc hq2 (Finset.notMem_singleton.mpr hq41) r hr.1 p hp hr.2 hpdiv⟩

set_option exponentiation.threshold 1024 in
/-- The balance supplies 1663 through exactly one simple prime. -/
theorem source_exists_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (h1663 : 1663 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 1663 ∣ p + 1 := by
  apply unique_source hP E h1663 (by decide)
  · exact no_root (by decide : (2 : ZMod 1663) ^ (831 : ℕ) = 1)
  · rw [add_comm]
    exact no_root (by decide : (41 : ZMod 1663) ^ (831 : ℕ) = 1)

private theorem no_even_root {q a t : ℕ}
    (hq : q.Prime) (hmod : q % 4 = 3) (hEven : 2 ∣ t) :
    ¬ q ∣ a ^ t + 1 := by
  obtain ⟨k, rfl⟩ := hEven
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (a ^ (2 * k) + 1) q).mpr hd
  push_cast at hz
  have hsq : ((a : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm k 2]
    exact eq_neg_of_add_eq_zero_left hz
  let y : ZMod q := (a : ZMod q) ^ k
  have hy : y ^ 2 = -1 := hsq
  have hy0 : y ≠ 0 := by
    intro hy0
    simp [hy0] at hy
  let u := (q - 1) / 2
  have hu : Odd u := Nat.odd_iff.mpr (by
    dsimp [u]
    clear * - hmod
    omega)
  have hqu : q - 1 = 2 * u := by
    dsimp [u]
    clear * - hmod
    omega
  have hF := ZMod.pow_card_sub_one_eq_one hy0
  rw [hqu, pow_mul, hy, hu.neg_pow, one_pow] at hF
  have htwo : (2 : ZMod q) = 0 := by
    have h := congrArg (fun x : ZMod q => x + 1) hF
    simpa only [neg_add_cancel, one_add_one_eq_two] using h.symm
  have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast htwo)
  have hqle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

private theorem second_source_bound {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : 1090927 ∣ q + 1) : 13091123 ≤ q := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hdiv
  have hodd := hq.eq_two_or_odd.resolve_left hq2
  have htwo : 2 ∣ q + 1 := by clear * - hodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hkPos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hmul : 1090927 * k < 1090927 * 12 := by
    rw [← hk]
    exact Nat.succ_lt_succ hsmall
  have hkLt := Nat.lt_of_mul_lt_mul_left hmul
  have hqForm : (1090927 * k - 1).Prime := by simpa [← hk] using hq
  have hcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 := by
    clear * - hkPos hkLt hkEven
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 37 ∣ 2181853) (by decide) (by decide)) hqForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4363707) (by decide) (by decide)) hqForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 6545561) (by decide) (by decide)) hqForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8727415) (by decide) (by decide)) hqForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 10909269) (by decide) (by decide)) hqForm

/-- The exceptional supplier 1090927 itself requires a simple prime at least 13091123. -/
theorem source_of_1090927 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : 2 ∣ m) (he : 2 ∣ e) (hp : 1090927 ∈ P) :
    ∃! q : ℕ, q ∈ P ∧ 1090927 ∣ q + 1 ∧ 13091123 ≤ q := by
  have hprime := (hP 1090927 hp).1
  have hnTwo := no_even_root (a := 2) hprime (by decide) hm
  have hnZ : ¬ 1090927 ∣ 1 + 41 ^ e := by
    rw [add_comm]
    exact no_even_root hprime (by decide) he
  obtain ⟨q, ⟨hq, hdiv⟩, huniq⟩ := unique_source hP E hp (by decide) hnTwo hnZ
  exact ⟨q, ⟨hq, hdiv, second_source_bound (hP q hq).1 (hP q hq).2 hdiv⟩,
    fun r hr => huniq r ⟨hr.1, hr.2.1⟩⟩

private theorem pure_form_bound {i j : ℕ} (hp : (1663 * (2 ^ i * 41 ^ j) - 1).Prime) :
    1663 * (2 ^ i * 41 ^ j) - 1 = 1090927 ∨
      1689607 ≤ 1663 * (2 ^ i * 41 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    right
    by_cases hi : 10 ≤ i
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> norm_num at hp
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i = 4
    · subst i
      exact Or.inl (by decide)
    right
    by_cases hi5 : 5 ≤ i
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi5
      norm_num at hpow
      omega
    · interval_cases i <;> first | exact (hi rfl).elim | norm_num at hp
  right
  have hpow : 41 ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hl := Nat.mul_le_mul hpos hpow
  norm_num at hl
  omega

set_option maxHeartbeats 1000000 in
/-- In the branch where 1663 supplies 13, a simple source of 1663 is 1090927 or at least 1689607. -/
theorem simple_source_eq_or_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h1663 : 1663 ∈ P) (hp : p ∈ P) (hd : 1663 ∣ p + 1) : p = 1090927 ∨ 1689607 ≤ p := by
  by_contra! hsmall
  obtain ⟨hne, hsmall⟩ := hsmall
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = 41
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    have hEq : p = 1663 * (2 ^ i * 41 ^ j) - 1 := by rw [← hij, ← hM, Nat.add_sub_cancel]
    exact (hEq ▸ pure_form_bound (hEq ▸ (hP p hp).1)).elim hne (not_le_of_gt hsmall)
  push Not at hall
  obtain ⟨r, hr, hr2, hrdM, hr41⟩ := hall
  have hrd : r ∣ p + 1 := by rw [hM]; exact hrdM.mul_left _
  have hMeven : 2 ∣ M := by
    have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    have hmod : (p + 1) % 2 = 0 := by clear * - hodd; omega
    rw [hM, Nat.mul_mod, show 1663 % 2 = 1 by decide, one_mul, Nat.mod_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have h2r : 2 * r ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm) hMeven hrdM
  have hrsmall : r < 508 := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r
    clear * - h hM hsmall
    omega
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrS : r ∈ S := by
    by_contra hns
    exact (not_lt_of_ge (show r ≤ 1285 by omega)) (hcut r hrP hns)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
  rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h3src p hp hrd] at hM
    clear * - hM hM0
    omega
  · exact h5no p hp hrd
  · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · rw [F3 13 (by decide) (by decide) (by decide) p hp 1663 h1663 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · obtain ⟨k, hk⟩ := h2r
    have hkOptions : k = 1 ∨ k = 2 ∨ k = 3 := by norm_num at hk; clear * - hk hM hsmall; omega
    rcases hkOptions with rfl | rfl | rfl
    · have hpEq : p = 422401 := by norm_num at hk; clear * - hk hM hsmall; omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 422401) (by decide) (by decide)) (hpEq ▸ (hP p hp).1)
    · have hpEq : p = 844803 := by norm_num at hk; clear * - hk hM hsmall; omega
      exact (by norm_num : ¬ Nat.Prime 844803) (hpEq ▸ (hP p hp).1)
    · have hpEq : p = 1267205 := by norm_num at hk; clear * - hk hM hsmall; omega
      exact (by norm_num : ¬ Nat.Prime 1267205) (hpEq ▸ (hP p hp).1)
  · rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · clear * - hrsmall
    omega

set_option maxHeartbeats 1500000 in
/-- In this large H2 branch, 1663 has a unique simple source equal to 1090927 or at least 1689607. -/
theorem simple_source_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h1663 : 1663 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 41 ∧ 1663 ∣ p + 1 ∧ (p = 1090927 ∨ 1689607 ≤ p) := by
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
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
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have hd32 : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 : 32 ≤ n.factorization 41 := by
    have he2 : 2 ≤ n.factorization 41 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
    exact Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hd32
  obtain ⟨p, ⟨hp, hdp⟩, huniq⟩ := source_exists_unique hP E
    (mem_of_dvd 1663 (by norm_num) (by decide) (by decide) h1663)
  have hpBound := simple_source_eq_or_large hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp))
    (mem_of_dvd 1663 (by norm_num) (by decide) (by decide) h1663) hp hdp
  refine ⟨p, ⟨(hP p hp).1, dvd_of_mem p hp, (hP p hp).2, ?_, hdp, hpBound⟩, ?_⟩
  · intro heq
    exact hzP (heq ▸ hp)
  · intro q hq
    exact huniq q ⟨mem_of_dvd q hq.1 hq.2.2.1 hq.2.2.2.1 hq.2.1, hq.2.2.2.2.1⟩

#print axioms source_exists_unique
#print axioms source_of_1090927
#print axioms simple_source_eq_or_large
#print axioms simple_source_of_large_h2

end OMA.Erdos1052Z41Source1663
