import Erdos1052H2Z41CoreWith1073733343

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private source_of_no_roots no_even_root166783 from Erdos1052H2Z41With26407Cap

/-- The core in which 448141918207 is the source of 166783. -/
def coreWith448141918207 : Finset ℕ := insert 448141918207 coreWith1073733343

/-- Two simple primes cannot both supply 166783. -/
theorem no_699452210437_with_448141918207 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith448141918207 ⊆ P) : 699452210437 ∉ P := by
  intro hp
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hc := (hP 166783 (hCore (by decide))).1
  exact (by decide : (448141918207 : ℕ) ≠ 699452210437)
    (F3 166783 hc (by decide) (by decide) 448141918207 (hCore (by decide))
      699452210437 hp (by decide) (by decide))

/-- With 448141918207 present, the only further simple prime below 10^12
can be the shared source 451104896503. -/
theorem additional_prime_gap_with_448141918207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith448141918207 ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWith448141918207) : p = 451104896503 ∨ 1000000000000 ≤ p := by
  by_cases hlarge : 1000000000000 ≤ p
  · exact Or.inr hlarge
  have hCore' : coreWith1073733343 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hout' : p ∉ coreWith1073733343 := fun h => hout (Finset.mem_insert_of_mem h)
  rcases additional_prime_cases_of_1073733343 hP E hm4 hCore' hp hout' (by omega)
    with rfl | h | rfl
  · exact (hout (by decide)).elim
  · exact Or.inl h
  · exact (no_699452210437_with_448141918207 hP E hCore hp).elim

/-- A simple source of 448141918207 is at least 14340541382623. -/
theorem supplier_bound_448141918207 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 448141918207 ∣ p + 1) : 14340541382623 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hp hp2 (by decide) hd
  have htsmall : t < 16 := by clear * - hsmall ht; omega
  have hEq : p = 2 * 448141918207 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  rw [hEq] at hp
  clear * - hp htpos htsmall
  interval_cases t
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 896283836413) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1792567672827) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1327 ∣ 2688851509241) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3585135345655) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4481419182069) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 149 ∣ 5377703018483) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 271 ∣ 6273986854897) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7170270691311) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8066554527725) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 8962838364139) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9859122200553) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 10755406036967) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 181 ∣ 11651689873381) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 12547973709795) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 13444257546209) (by decide) (by decide) hp

/-- For even e, 448141918207 has a unique simple source. -/
theorem source_of_448141918207 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hq : 448141918207 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 448141918207 ∣ p + 1 ∧ 14340541382623 ≤ p := by
  have hqPrime := (hP _ hq).1
  exact source_of_no_roots hP E hq (by decide)
    (no_even_root166783 hqPrime (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 hqPrime (by decide) he2)
    (fun _ hp hd => supplier_bound_448141918207 (hP _ hp).1 (hP _ hp).2 hd)

private theorem cofactor_prime_of_source_1073733343 {m e p t r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith1073733343 ⊆ P) (hp : p ∈ P)
    (ht : p + 1 = 2 * 1073733343 * t) (htpos : 0 < t) (htsmall : t < 16384)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrt : r ∣ t) : r = 41 ∨ r = 3361 := by
  by_cases hr41 : r = 41
  · exact Or.inl hr41
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hd : 1073733343 ∣ p + 1 := ⟨2 * t, by rw [ht]; ring⟩
  have hdle := Nat.le_of_dvd (Nat.succ_pos p) hd
  have unavailable (s : ℕ) (hs : s ≤ 1048447) (hps : p = s) : False := by omega
  have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htsmall
  have hrCore : r ∈ coreWith1073733343 := by
    by_contra hn
    have := additional_prime_bound_with_1073733343 hP E hCore r hrP hn
    omega
  have hc : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨ r = 1303 ∨
      r = 3301 ∨ r = 3361 ∨ r = 8191 := by
    simp only [coreWith1073733343, coreWith33554167, coreWith131071, Finset.mem_insert,
      Finset.mem_singleton] at hrCore
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (unavailable 5 (by decide) (h3src p hp hrd)).elim
  · exact (h5no p hp hrd).elim
  · exact (unavailable 13 (by decide)
      (F3 7 hr hr2 (by decide) p hp 13 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 3301 (by decide)
      (F3 13 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 3301 (by decide)
      (F3 127 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 1303 (by decide)
      (F3 163 hr hr2 (by decide) p hp 1303 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 166783 (by decide)
      (F3 1303 hr hr2 (by decide) p hp 166783 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 26407 (by decide)
      (F3 3301 hr hr2 (by decide) p hp 26407 (hCore (by decide)) hrd (by decide))).elim
  · exact Or.inr rfl
  · exact (unavailable 1048447 (by decide)
      (F3 8191 hr hr2 (by decide) p hp 1048447 (hCore (by decide)) hrd (by decide))).elim

private theorem source_1073733343_smooth_cofactor {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 16384)
    (hp : (2 * 1073733343 * (2 ^ i * 41 ^ j) - 1).Prime) : False := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 14) (l := 3) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2147466685) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4294933371) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 8589866743) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17179733487) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 34359466975) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 68718933951) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 137437867903) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 274875735807) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 549751471615) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1099502943231) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 2199005886463) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4398011772927) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8796023545855) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17592047091711) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 88046134125) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 653 ∣ 176092268251) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 352184536503) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 28517 ∣ 704369073007) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1408738146015) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 2817476292031) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5634952584063) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 37 ∣ 11269905168127) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22539810336255) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3609891499165) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7219782998331) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 271 ∣ 14439565996663) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28879131993327) (by decide) (by decide) hp

/-- A simple source of 1073733343 in its least-source core is at least 35184094183423. -/
theorem supplier_bound_1073733343_in_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith1073733343 ⊆ P)
    (hp : p ∈ P) (hd : 1073733343 ∣ p + 1) : 35184094183423 ≤ p := by
  by_contra! hsmall
  have hpPrime := (hP p hp).1
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hpPrime (hP p hp).2 (by decide) hd
  have htsmall : t < 16384 := by clear * - hsmall ht; omega
  have hcofactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrt : r ∣ t) :=
    cofactor_prime_of_source_1073733343 hP E hm4 hCore hp ht htpos htsmall hr hr2 hrt
  have hpEq : p = 2 * 1073733343 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨k, hk⟩ := h3361
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hk; omega
    have hklt : k < 5 := by omega
    obtain ⟨i, rfl⟩ := two_pow_of_no_odd_prime (M := k) (by
      intro r hr hr2 hrd
      have hrle := Nat.le_of_dvd hkpos hrd
      rcases hcofactor r hr hr2 (hk ▸ hrd.mul_left 3361) with rfl | rfl <;> omega)
    have hi : i < 3 := by
      by_contra! hi
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      omega
    have hprime : (2 * 1073733343 * (3361 * 2 ^ i) - 1).Prime := (hpEq.trans (by rw [hk])) ▸ hpPrime
    clear * - hi hprime
    interval_cases i
    · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7217635531645) (by decide) (by decide) hprime
    · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14435271063291) (by decide) (by decide) hprime
    · exact Nat.not_prime_of_dvd_of_lt (by decide : 41 ∣ 28870542126583) (by decide) (by decide) hprime
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' (z := 41) (by
    intro r hr hr2 hrd
    rcases hcofactor r hr hr2 hrd with h | rfl
    · exact h
    · exact (h3361 hrd).elim)
  rw [hform] at hpEq htsmall
  exact source_1073733343_smooth_cofactor htsmall (hpEq ▸ hpPrime)

end OMA.Erdos1052Z41With26407
