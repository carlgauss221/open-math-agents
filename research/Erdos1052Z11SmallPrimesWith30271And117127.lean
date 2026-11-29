import Erdos1052Z11CutoffsAfter30271
import Erdos1052Z11ThirdWith30271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallPrimesWith30271And117127

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11SecondWith30271
  (extendedCore candidates successor_support_of_smaller_divisors)
open OMA.Erdos1052Z11ThirdWith30271 (thirdCore no_small_source)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private shape_of_supported_successor candidate_of_shape from Erdos1052Z11SecondWith30271

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The core enlarged by 30271, 117127, and the small source 1331923. -/
def sourceCore : Finset ℕ := insert 1331923 (thirdCore 117127)

def candidatesWithSource : Finset ℕ := {933151, 979423, 1283083}

private theorem small_primes_of_support {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (h240283 : 240283 ∉ P) (hp : p ∈ P) (hout : p ∉ sourceCore)
    (hSmaller : ∀ q ∈ P, q < p → q ∣ p + 1 → q ∈ sourceCore)
    (hLo : 733148 ≤ p) (hHi : p < 1500000) : p ∈ candidatesWithSource := by
  have hout' : p ∉ extendedCore := fun h => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  obtain ⟨_, _, _, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hthree : ¬ 3 ∣ p + 1 :=
    fun hd => hout' (h3 p hp hd ▸ (by decide : 5 ∈ extendedCore))
  have hNo117127 := no_small_source (Or.inl rfl : 117127 = 117127 ∨ 117127 = 131071 ∨ 117127 = 228223)
    (hP p hp).1 (hP p hp).2 hthree hHi
  have hsmaller (q : ℕ) (hq : q ∈ P) (hlt : q < p) (hd : q ∣ p + 1) : q ∈ extendedCore := by
    have hqM := hSmaller q hq hlt hd
    simp only [sourceCore, thirdCore, Finset.mem_insert] at hqM
    rcases hqM with rfl | rfl | hqM
    · have hlarge := two_mul_le (hP 1331923 hq).1 (hP 1331923 hq).2 (hP p hp).1 (hP p hp).2 hd
      exact ((by decide : ¬ 2663846 ≤ 1500000) (hlarge.trans (Nat.succ_le_of_lt hHi))).elim
    · exact (hNo117127 hd).elim
    · exact hqM
  obtain ⟨hS, hSq⟩ := successor_support_of_smaller_divisors hP E hm he hC h30271 hp hout' hsmaller
  obtain ⟨a, ha, b, hb, c, hc, hf⟩ :=
    shape_of_supported_successor (hP 30271 h30271).1 hHi hS hSq
  have hCases := candidate_of_shape (hP p hp).1
    ((by decide : 93875 ≤ 733148).trans hLo) hHi (fun h => h240283 (h ▸ hp)) ha hb hc hf
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hCases
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ 733148 ≤ 117127) hLo).elim
  · exact ((by decide : ¬ 733148 ≤ 131071) hLo).elim
  · exact ((by decide : ¬ 733148 ≤ 228223) hLo).elim
  · exact ((by decide : ¬ 733148 ≤ 493567) hLo).elim
  · exact ((by decide : ¬ 733148 ≤ 524287) hLo).elim
  · exact ((by decide : ¬ 733148 ≤ 676147) hLo).elim
  · decide
  · decide
  · decide
  · exact (hout (by decide : 1331923 ∈ sourceCore)).elim

/-- The cutoff 733148 and the sieve raise the lower bound for all
primes outside the core with 117127 and 1331923 to 933151. -/
theorem additional_ge_933151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (h240283 : 240283 ∉ P) (hLo : ∀ p ∈ P, p ∉ sourceCore → 733148 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ sourceCore) : 933151 ≤ p := by
  by_contra! hn
  let R := P.filter (fun p => p ∉ sourceCore)
  have hR : R.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hout⟩⟩
  let q := R.min' hR
  obtain ⟨hq, hqout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ sourceCore) : q ≤ r :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hqsmall := (hmin p hp hout).trans_lt hn
  have hsmaller (r : ℕ) (hr : r ∈ P) (hlt : r < q) : r ∈ sourceCore := by
    by_contra hrout
    exact (not_lt_of_ge (hmin r hr hrout)) hlt
  have hCandidates := small_primes_of_support hP E hm he hC h30271 h240283 hq hqout
    (fun r hr hlt _ => hsmaller r hr hlt) (hLo q hq hqout)
    (hqsmall.trans (by decide : 933151 < 1500000))
  have hqge : 933151 ≤ q := by
    simp only [candidatesWithSource, Finset.mem_insert, Finset.mem_singleton] at hCandidates
    change q = 933151 ∨ q = 979423 ∨ q = 1283083 at hCandidates
    rcases hCandidates with h | h | h
    · exact h.symm ▸ le_rfl
    · exact h.symm ▸ (by decide : 933151 ≤ 979423)
    · exact h.symm ▸ (by decide : 933151 ≤ 1283083)
  exact (not_lt_of_ge hqge) hqsmall

/-- In the same configuration every simple prime below 1500000 outside
the enlarged core belongs to the three-element candidate list. -/
theorem additional_below_1500000 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (h240283 : 240283 ∉ P) (hLo : ∀ p ∈ P, p ∉ sourceCore → 733148 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ sourceCore) (hHi : p < 1500000) :
    p ∈ candidatesWithSource := by
  apply small_primes_of_support hP E hm he hC h30271 h240283 hp hout _ (hLo p hp hout) hHi
  intro q hq _ hd
  by_contra hn
  have hqge := additional_ge_933151 hP E hm he hC h30271 h240283 hLo hq hn
  have hlarge := two_mul_le (hP q hq).1 (hP q hq).2 (hP p hp).1 (hP p hp).2 hd
  omega

/-- At most one of the three candidates can occur, since each supplies 241. -/
theorem candidates_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P)
    (hpC : p ∈ candidatesWithSource) (hqC : q ∈ candidatesWithSource) : p = q := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hd))
  have hdiv {r : ℕ} (hr : r ∈ candidatesWithSource) : 241 ∣ r + 1 := by
    simp only [candidatesWithSource, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  exact (facts hP hK E).2.2.1 241 (by decide) (by decide) (by decide) p hp q hq
    (hdiv hpC) (hdiv hqC)

/-- With both 117127 and 1331923 present, every simple prime outside
the enlarged core is at least 933151 and the only possible further primes below
1500000 are 933151, 979423, and 1283083. -/
theorem further_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (h240283 : 240283 ∉ P) (h117127 : 117127 ∈ P) (h1331923 : 1331923 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ sourceCore) :
    933151 ≤ p ∧ (p < 1500000 → p ∈ candidatesWithSource) := by
  have hCPlus : OMA.Erdos1052Z11CutoffsAfter30271.coreWith30271 ⊆ P :=
    Finset.insert_subset h30271 hC
  have hlo (q : ℕ) (hq : q ∈ P) (hqOut : q ∉ sourceCore) : 733148 ≤ q := by
    have hqOut' : q ∉ OMA.Erdos1052Z11CutoffsAfter30271.coreWith30271 :=
      fun h => hqOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hn1 : q ≠ 117127 := fun h => hqOut (h ▸ (by decide : 117127 ∈ sourceCore))
    have hn2 : q ≠ 1331923 := fun h => hqOut (h ▸ (by decide : 1331923 ∈ sourceCore))
    exact (OMA.Erdos1052Z11CutoffsAfter30271.further_cutoffs_with_1331923
      hP E hCPlus h1331923 hq hqOut' hn2).1 h117127 hn1
  exact ⟨additional_ge_933151 hP E hm he hC h30271 h240283 hlo hp hout,
    additional_below_1500000 hP E hm he hC h30271 h240283 hlo hp hout⟩

end OMA.Erdos1052Z11SmallPrimesWith30271And117127
