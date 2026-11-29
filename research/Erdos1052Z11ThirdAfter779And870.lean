import Erdos1052Z11NextUpperAfter779And870
import Erdos1052Z11LeastAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdAfter779And870

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263
  (coreWithTwo further_ge_of_two excludes_348372991_of_87093247)
open OMA.Erdos1052Z11NextUpperAfter779And870 (impossible_all_further_far)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211

set_option maxRecDepth 16384

def candidates : Finset ℕ := {119002003, 252706303, 253755391, 428717761, 453519571}

/-- When 77948683 and 87093247 are present, the least remaining prime is in this finite set. -/
theorem third_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWithTwo ∧ ∀ q ∈ P, q ∉ coreWithTwo → p ≤ q := by
  classical
  have hCtwo : coreWithTwo ⊆ P := Finset.insert_subset h870 (Finset.insert_subset h779 hC)
  have hSmall : ∃ q ∈ P, q ∉ coreWithTwo ∧ q < 453519572 := by
    by_contra! h
    exact impossible_all_further_far hP E hm4 he4 hC h779 h870 h
  obtain ⟨q, hq, hqout, hqHi⟩ := hSmall
  have hex : ∃ p, p ∈ P ∧ p ∉ coreWithTwo := ⟨q, hq, hqout⟩
  let p := Nat.find hex
  obtain ⟨hp, hpout⟩ := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hro : r ∉ coreWithTwo) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hro⟩
  have hpHi := (hmin q hq hqout).trans_lt hqHi
  have hpLo := further_ge_of_two hP E hCtwo p hp hpout
  have hpCore : p ∉ coreWith103 :=
    fun h => hpout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ r ∈ smallSources c, 453519572 ≤ r) ∧ 453519572 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcLt : c < p := by have := hc.two_le; omega
    have hcSet : c ∈ coreWithTwo := by
      by_contra hx
      exact (not_le_of_gt hcLt) (hmin c hcP hx)
    by_contra hcOut
    have hcExtra : c ∈ ({87093247, 77948683} : Finset ℕ) := by
      simpa only [coreWithTwo, Finset.mem_insert, Finset.mem_singleton, hcOut, or_false] using hcSet
    obtain ⟨hcT, hcK, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
    obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
      unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
    have heq := hF.2.2.1 c hc hc2 hcK p hp r hr hcd hrd
    have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
    exact (not_le_of_gt hpHi) (heq.symm ▸ hrLo)
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
    (hpLo.trans' (by decide)) (hpHi.trans (by decide))
  have hNo348 : 348372991 ∉ P := excludes_348372991_of_87093247 hP E h870
  have hp348 : p ≠ 348372991 := fun heq => hNo348 (heq ▸ hp)
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      118331000 ≤ r → r < 453519572 → r ≠ 348372991 → r ∈ candidates := by decide
  exact ⟨p, hChecked p hmem hpLo hpHi hp348, hp, hpout, hmin⟩

/-- The next least simple prime after 77948683 and 87093247 is classified on n. -/
theorem third_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWithTwo ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithTwo → p ≤ q := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hC : coreWith103 ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := core_primes q hq
    exact hmem hqPrime hq2 hq11 (hD q hq)
  obtain ⟨p, hpc, hp, hpo, hnext⟩ := third_cases_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) (hmem prime87093247 (by decide) (by decide) h870)
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11ThirdAfter779And870
