import Erdos1052Z11NextUpperAfter453519571
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SieveAfter738197503

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The core after including 738197503 as the fourth exterior simple prime. -/
def coreWith738 : Finset ℕ := insert 738197503 coreWith453

/-- Every exterior simple prime at most 1289301463 is one of these three. -/
theorem small_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ c ∈ P, c ∉ coreWith453 → 738197503 ≤ c)
    (hp : p ∈ P) (hpOut : p ∉ coreWith738) (hHi : p ≤ 1289301463) :
    p = 907039141 ∨ p = 959512447 ∨ p = 1289301463 := by
  have hp453 : p ∉ coreWith453 := fun h => hpOut (Finset.mem_insert_of_mem h)
  have hpNe : p ≠ 738197503 := fun h => hpOut (Finset.mem_insert.mpr (Or.inl h))
  have hpLo := lt_of_le_of_ne (hFourth p hp hp453) hpNe.symm
  by_cases h453div : 453519571 ∣ p + 1
  · left
    have h2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    have hcop := (Nat.coprime_primes Nat.prime_two (hP 453519571 h453).1).mpr (by decide)
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 h453div
    change p + 1 = 907039142 * k at hk
    omega
  have hpCore : p ∉ coreWith103 :=
    fun h => hp453 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ (∀ r ∈ smallSources c, 1289301464 ≤ r) ∧
      1289301464 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcSet : c ∈ coreWith453 := by
      by_contra hOut
      have hcP := hF.1 c hc hc2 hc11' p hp hcd
      have hcLo := hFourth c hcP hOut
      have hcHi := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
      omega
    by_contra hcOut
    have hcNe : c ≠ 453519571 := fun h => h453div (h ▸ hcd)
    have hcExtra : c ∈ ({87093247, 77948683} : Finset ℕ) := by
      simpa only [coreWith453, coreWithTwo, Finset.mem_insert, Finset.mem_singleton,
        hcNe, hcOut, false_or, or_false] using hcSet
    have hcP : c ∈ P := by
      rcases Finset.mem_insert.mp hcExtra with rfl | h
      · exact h870
      · exact (Finset.mem_singleton.mp h).symm ▸ h779
    obtain ⟨hcT, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
    obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
      unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
    have heq := hF.2.2.1 c hc hc2 hc11' p hp r hr hcd hrd
    have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
    exact (not_le_of_gt (Nat.lt_succ_of_le hHi)) (heq.symm ▸ hrLo)
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors (by omega) (by omega)
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      738197503 < r → r ≤ 1289301463 → r = 959512447 ∨ r = 1289301463 := by decide
  exact Or.inr (hChecked p hmem hpLo hHi)

end OMA.Erdos1052Z11SieveAfter738197503
