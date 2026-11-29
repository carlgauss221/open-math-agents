import Erdos1052Z11ThirdAfter30271And228223
import Erdos1052Z11ThirdWith30271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallPrimesAfter228223And524287

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11SecondWith30271
  (extendedCore successor_support_of_smaller_divisors)
open OMA.Erdos1052Z11ThirdWith30271 (no_small_source)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private shape_of_supported_successor candidate_of_shape from Erdos1052Z11SecondWith30271
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The forced simple-prime set after the first three additional primes
30271, 228223, and 524287. -/
def enlargedCore : Finset ℕ := insert 524287 (insert 228223 extendedCore)

def candidates : Finset ℕ :=
  {676147, 933151, 979423, 1048573, 1283083, 1331923, 1352293}

def candidatesBelow1331924 : Finset ℕ :=
  {676147, 933151, 979423, 1048573, 1283083, 1331923}

private theorem not_mem_extendedCore {p : ℕ} (h : p ∉ enlargedCore) :
    p ∉ extendedCore :=
  fun hp => h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))

private theorem ne_524287 {p : ℕ} (h : p ∉ enlargedCore) : p ≠ 524287 :=
  fun e => h (e ▸ (by decide : 524287 ∈ enlargedCore))

private theorem ne_228223 {p : ℕ} (h : p ∉ enlargedCore) : p ≠ 228223 :=
  fun e => h (e ▸ (by decide : 228223 ∈ enlargedCore))

private theorem no_228223_dvd {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hp : p ∈ P) (hout : p ∉ extendedCore) (hHi : p < 1500000) :
    ¬ 228223 ∣ p + 1 := by
  obtain ⟨_, _, _, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hNo3 : ¬ 3 ∣ p + 1 :=
    fun hd => hout (h3 p hp hd ▸ (by decide : 5 ∈ extendedCore))
  exact no_small_source
    (Or.inr (Or.inr rfl) : 228223 = 117127 ∨ 228223 = 131071 ∨ 228223 = 228223)
    (hP p hp).1 (hP p hp).2 hNo3 hHi

private theorem cases_of_supported_successor {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : extendedCore ⊆ P)
    (h240283 : 240283 ∉ P) (hp : p ∈ P) (hout : p ∉ enlargedCore)
    (hSmaller : ∀ q ∈ P, q < p → q ∣ p + 1 → q ∈ extendedCore)
    (hLo : 524287 ≤ p) (hHi : p < 1500000) :
    p = 676147 ∨ p = 933151 ∨ p = 979423 ∨ p = 1283083 ∨ p = 1331923 := by
  have hC0 : core ⊆ P := fun _ h => hC (Finset.mem_insert_of_mem h)
  have h30271 : 30271 ∈ P := hC (by decide)
  obtain ⟨hs, hsq⟩ := successor_support_of_smaller_divisors
    hP E hm he hC0 h30271 hp (not_mem_extendedCore hout) hSmaller
  obtain ⟨a, ha, b, hb, c, hc, hf⟩ :=
    shape_of_supported_successor (hP 30271 h30271).1 hHi hs hsq
  have hCases := candidate_of_shape (hP p hp).1
    ((by decide : 93875 ≤ 524287).trans hLo) hHi (fun h => h240283 (h ▸ hp)) ha hb hc hf
  simp only [OMA.Erdos1052Z11SecondWith30271.candidates, Finset.mem_insert,
    Finset.mem_singleton] at hCases
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ 524287 ≤ 117127) hLo).elim
  · exact ((by decide : ¬ 524287 ≤ 131071) hLo).elim
  · exact ((by decide : ¬ 524287 ≤ 228223) hLo).elim
  · exact ((by decide : ¬ 524287 ≤ 493567) hLo).elim
  · exact (ne_524287 hout rfl).elim
  all_goals decide

/-- In this branch, 676147 is the only additional prime at most 750000. -/
theorem additional_below_750001 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : extendedCore ⊆ P) (h240283 : 240283 ∉ P)
    (hMin : ∀ q ∈ P, q ∉ extendedCore → q ≠ 228223 → 524287 ≤ q)
    (hp : p ∈ P) (hout : p ∉ enlargedCore) (hHi : p < 750001) :
    p = 676147 := by
  have hHi' := hHi.trans (by decide : 750001 < 1500000)
  have hNo := no_228223_dvd hP E hm hp (not_mem_extendedCore hout) hHi'
  have hSmaller (q : ℕ) (hq : q ∈ P) (_ : q < p) (hd : q ∣ p + 1) : q ∈ extendedCore := by
    by_contra hqout
    by_cases heq : q = 228223
    · exact hNo (heq ▸ hd)
    have hlo := hMin q hq hqout heq
    have hlarge := two_mul_le (hP q hq).1 (hP q hq).2 (hP p hp).1 (hP p hp).2 hd
    omega
  have hlo := hMin p hp (not_mem_extendedCore hout) (ne_228223 hout)
  rcases cases_of_supported_successor hP E hm he hC h240283 hp hout hSmaller hlo hHi'
    with h | h | h | h | h
  · exact h
  · exact ((by decide : ¬ (933151 : ℕ) < 750001) (h ▸ hHi)).elim
  · exact ((by decide : ¬ (979423 : ℕ) < 750001) (h ▸ hHi)).elim
  · exact ((by decide : ¬ (1283083 : ℕ) < 750001) (h ▸ hHi)).elim
  · exact ((by decide : ¬ (1331923 : ℕ) < 750001) (h ▸ hHi)).elim

private theorem eq_of_small_source {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 q) (hd : q ∣ p + 1) (hHi : p + 1 < (2 * q) * 2) :
    p = 2 * q - 1 := by
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 hc hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hkl : k < 2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (2 * q) h
    rw [← hk] at hm
    exact (Nat.not_le_of_lt hHi) hm
  have h1 : k = 1 := by omega
  rw [h1, mul_one] at hk
  omega

/-- Classifies every simple prime below 1500000 outside the enlarged core,
not just its least such simple prime. -/
theorem additional_below_1500000_of_minimum {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : extendedCore ⊆ P) (h240283 : 240283 ∉ P)
    (hMin : ∀ q ∈ P, q ∉ extendedCore → q ≠ 228223 → 524287 ≤ q)
    (hp : p ∈ P) (hout : p ∉ enlargedCore) (hHi : p < 1500000) :
    p ∈ candidates := by
  by_cases h524 : 524287 ∣ p + 1
  · have hpEq : p = 1048573 := eq_of_small_source (hP p hp).1 (hP p hp).2
      (by decide : Nat.Coprime 2 524287) h524 (by omega)
    subst p
    decide
  by_cases h676 : 676147 ∣ p + 1
  · have hpEq : p = 1352293 := eq_of_small_source (hP p hp).1 (hP p hp).2
      (by decide : Nat.Coprime 2 676147) h676 (by omega)
    subst p
    decide
  have hNo := no_228223_dvd hP E hm hp (not_mem_extendedCore hout) hHi
  have hSmaller (q : ℕ) (hq : q ∈ P) (_ : q < p) (hd : q ∣ p + 1) : q ∈ extendedCore := by
    by_contra hqout
    by_cases hq228 : q = 228223
    · exact hNo (hq228 ▸ hd)
    by_cases hq524 : q = 524287
    · exact h524 (hq524 ▸ hd)
    have hqE : q ∉ enlargedCore := by simp [enlargedCore, hq228, hq524, hqout]
    have hlarge := two_mul_le (hP q hq).1 (hP q hq).2 (hP p hp).1 (hP p hp).2 hd
    have hqHi : q < 750001 := by omega
    have hqEq := additional_below_750001 hP E hm he hC h240283 hMin hq hqE hqHi
    exact h676 (hqEq ▸ hd)
  have hlo := hMin p hp (not_mem_extendedCore hout) (ne_228223 hout)
  rcases cases_of_supported_successor hP E hm he hC h240283 hp hout hSmaller hlo hHi
    with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Apply the classification using the known third-minimum theorem and
the absence of 493567. -/
theorem additional_below_1500000 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : extendedCore ⊆ P) (h240283 : 240283 ∉ P) (h228223 : 228223 ∈ P)
    (hNo493567 : 493567 ∉ P)
    (hMin : ∀ q ∈ P, q ∉ extendedCore → 228223 ≤ q)
    (hp : p ∈ P) (hout : p ∉ enlargedCore) (hHi : p < 1500000) :
    p ∈ candidates := by
  obtain ⟨q, hq, _, _, hqCase, hLeast⟩ :=
    OMA.Erdos1052Z11ThirdAfter30271And228223.third_additional_cases_of_balance
      hP E hm he h13 hC h240283 h228223 hMin
  have hqEq : q = 524287 := hqCase.resolve_left (fun h => hNo493567 (h ▸ hq))
  have hMin' (r : ℕ) (hr : r ∈ P) (hrout : r ∉ extendedCore) (hrne : r ≠ 228223) :
      524287 ≤ r := hqEq ▸ hLeast r hr hrout hrne
  exact additional_below_1500000_of_minimum hP E hm he hC h240283 hMin' hp hout hHi

/-- At the sharper cutoff the only extra excluded value is 1352293. -/
theorem candidate_below_1331924 {p : ℕ} (hp : p ∈ candidates) (hHi : p < 1331924) :
    p ∈ candidatesBelow1331924 := by
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | exact ((by decide : ¬ (1352293 : ℕ) < 1331924) hHi).elim

/-- Any two of the three candidates whose successors supply 241 are equal. -/
theorem candidates_with_241_unique {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hq : q ∈ P) (hpC : p = 933151 ∨ p = 979423 ∨ p = 1283083)
    (hqC : q = 933151 ∨ q = 979423 ∨ q = 1283083) :
    p = q := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hd))
  have hdiv {r : ℕ} (hr : r = 933151 ∨ r = 979423 ∨ r = 1283083) : 241 ∣ r + 1 := by
    rcases hr with rfl | rfl | rfl <;> decide
  exact (facts hP hK E).2.2.1 241 (by decide) (by decide) (by decide) p hp q hq
    (hdiv hpC) (hdiv hqC)

/-- 1352293 supplies 676147, and 979423 cannot coexist with either,
since 676147 and 979423 would both supply 127. -/
theorem restrictions_on_676147 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    (1352293 ∈ P → 676147 ∈ P) ∧ (979423 ∈ P → 676147 ∉ P ∧ 1352293 ∉ P) := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hPrime : (676147 : ℕ).Prime := by
    have hAux : (112691 : ℕ).Prime := by
      apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
        [2, 5, 59, 191] (by decide) _ (by decide) (by decide)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    apply prime_of_lucas_list (a := 14) (fuel := 20) (by decide)
      [2, 3, 112691] (by decide) _ (by decide) (by decide)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.prime_two
    · decide
    · exact hAux
  have hBefore (hp : 1352293 ∈ P) : 676147 ∈ P :=
    F1 676147 hPrime (by decide) (by decide) 1352293 hp (by decide)
  refine ⟨hBefore, fun hp => ?_⟩
  have hNo (hq : 676147 ∈ P) : False :=
    (by decide : (979423 : ℕ) ≠ 676147)
      (F3 127 (by decide) (by decide) (by decide) 979423 hp 676147 hq (by decide) (by decide))
  exact ⟨hNo, fun hq => hNo (hBefore hq)⟩

end OMA.Erdos1052Z11SmallPrimesAfter228223And524287
