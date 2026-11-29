import Erdos1052Z11NextUpperAfter453519571
import Erdos1052Z11LeastAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthAfter453519571

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453 impossible_all_further_far)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384

def candidates : Finset ℕ := {738197503, 907039141}

/-- With 453519571 third, the next exterior prime is 738197503 or 907039141. -/
theorem fourth_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hThird : ∀ p ∈ P, p ∉ coreWithTwo → 453519571 ≤ p) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith453 ∧ ∀ q ∈ P, q ∉ coreWith453 → p ≤ q := by
  classical
  have hSmall : ∃ q ∈ P, q ∉ coreWith453 ∧ q < 907039142 := by
    by_contra! h
    exact impossible_all_further_far hP E hm4 he4 hC h779 h870 h453 h
  obtain ⟨q, hq, hqout, hqHi⟩ := hSmall
  have hex : ∃ p, p ∈ P ∧ p ∉ coreWith453 := ⟨q, hq, hqout⟩
  let p := Nat.find hex
  obtain ⟨hp, hpout⟩ := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hro : r ∉ coreWith453) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hro⟩
  have hpHi := (hmin q hq hqout).trans_lt hqHi
  have hpTwo : p ∉ coreWithTwo := fun h => hpout (Finset.mem_insert_of_mem h)
  have hpNe : p ≠ 453519571 := fun h => hpout (Finset.mem_insert.mpr (Or.inl h))
  have hpLo := lt_of_le_of_ne (hThird p hp hpTwo) hpNe.symm
  refine ⟨p, ?_, hp, hpout, hmin⟩
  by_cases h453div : 453519571 ∣ p + 1
  · have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 453519571).mul_dvd_of_dvd_of_dvd hd2 h453div
    change p + 1 = 907039142 * k at hk
    have heq : p = 907039141 := by omega
    rw [heq]
    decide
  have hpCore : p ∉ coreWith103 :=
    fun h => hpTwo (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ r ∈ smallSources c, 907039142 ≤ r) ∧ 907039142 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcLt : c < p := by have := hc.two_le; omega
    have hcSet : c ∈ coreWith453 := by
      by_contra hx
      exact (not_le_of_gt hcLt) (hmin c hcP hx)
    by_contra hcOut
    have hcNe : c ≠ 453519571 := fun heq => h453div (heq ▸ hcd)
    have hcExtra : c ∈ ({87093247, 77948683} : Finset ℕ) := by
      simpa only [coreWith453, coreWithTwo, Finset.mem_insert, Finset.mem_singleton,
        hcNe, hcOut, false_or, or_false] using hcSet
    obtain ⟨hcT, hcK, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
    obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
      unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
    have heq := hF.2.2.1 c hc hc2 hcK p hp r hr hcd hrd
    have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
    exact (not_le_of_gt hpHi) (heq.symm ▸ hrLo)
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
    (by omega) (hpHi.trans (by decide))
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      453519571 < r → r < 907039142 → r ∈ candidates := by decide
  exact hChecked p hmem hpLo hpHi

private theorem prime19813 : Nat.Prime 19813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide)
    [2, 2, 3, 13, 127] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime453519571 : Nat.Prime 453519571 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide)
    [2, 3, 5, 7, 109, 19813] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime19813

/-- If 453519571 is third, the two alternatives for the fourth hold on n. -/
theorem fourth_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith453 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith453 → p ≤ q := by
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
  have hmin (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWithTwo) : 453519571 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hThird q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨p, hpc, hp, hpo, hnext⟩ := fourth_cases_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453) hmin
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11FourthAfter453519571
