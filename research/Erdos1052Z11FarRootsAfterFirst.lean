import Erdos1052Z11SuppliesFirstShape
import Erdos1052Z11SuppliesFirstSieve
import Erdos1052Z11SecondCoreSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarRootsAfterFirst

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SuppliesFirstShape (supplies_first_shape)
open OMA.Erdos1052Z11SuppliesFirstSieve (pairCandidates pair_cases)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates second_candidate_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private free free_data from Erdos1052Z11Core45FarSieveData

/-- Far candidates below the weighted first exterior cutoff. -/
def farFirsts (b : ℕ) : Finset ℕ :=
  (farCandidates b).filter (fun p => p < 600000000000000000000)

/-- Factors still available after inserting the first exterior prime. -/
def availableAfter (b p : ℕ) : Finset ℕ :=
  insert p ((free b).filter (fun r => ¬ r ∣ p + 1))

/-- Candidates for a supported exterior root after inserting the first exterior prime. -/
def rootCandidatesAfter (b p : ℕ) : Finset ℕ :=
  (secondCandidates b).filter (fun q =>
    ¬ p ∣ q + 1 ∧ ∀ r ∈ free b, ¬ (r ∣ p + 1 ∧ r ∣ q + 1)) ∪
    (if p = 574669824898593973831 then {1149339649797187947661} else ∅)

/-- A successor factor in the enlarged core must still be available after the insertion. -/
theorem factor_mem_available_after {m e b p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ s ∈ P, s.Prime ∧ s ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ s ∈ P, (s + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ s ∈ P, s)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P) (hq : q ∈ P) (hqOut : q ∉ insert p (coreWith2179742219647188991 b))
    (hrPrime : r.Prime) (hrTwo : r ≠ 2) (hrEleven : r ≠ 11) (hrDiv : r ∣ q + 1)
    (hrIn : r ∈ insert p (coreWith2179742219647188991 b)) :
    r ∈ availableAfter b p := by
  rcases Finset.mem_insert.mp hrIn with rfl | hrCore
  · exact Finset.mem_insert_self _ _
  obtain ⟨_, _, hCover⟩ := free_data b hb
  obtain ⟨_, _, hUnique, hFive, _, _, _, hSixtyOne⟩ := facts hP (supported_eleven (e := e)) E
  have hrFree : r ∈ free b := by
    rcases hCover r hrCore with rfl | rfl | hFree | ⟨s, hs, hsDiv⟩
    · exact (hFive 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) q hq hrDiv).elim
    · exact (hSixtyOne 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) q hq hrDiv).elim
    · exact hFree
    · have hEq := hUnique r hrPrime hrTwo (by simpa using hrEleven) q hq s (hCore hs) hrDiv hsDiv
      exact (hqOut (Finset.mem_insert_of_mem (hEq.symm ▸ hs))).elim
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨hrFree, ?_⟩
  intro hpDiv
  have hEq := hUnique r hrPrime hrTwo (by simpa using hrEleven) q hq p hp hrDiv hpDiv
  exact hqOut (Finset.mem_insert.mpr (Or.inl hEq))

/-- The sieve covers every exterior root in the stated interval whose successor
has all its odd factors other than 11 in the enlarged core. -/
theorem root_mem_candidates_after {m e b p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P) (hpFirst : p ∈ farFirsts b) (hq : q ∈ P)
    (hqOut : q ∉ insert p (coreWith2179742219647188991 b))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 →
      r ∈ insert p (coreWith2179742219647188991 b))
    (hLo : 900000000000000000000 ≤ q) (hHi : q < 6700000000000000000000) :
    q ∈ rootCandidatesAfter b p := by
  obtain ⟨hpFar, hpHi⟩ := Finset.mem_filter.mp hpFirst
  have hpq : p < q := hpHi.trans_le ((by decide : 600000000000000000000 ≤ 900000000000000000000).trans hLo)
  rw [rootCandidatesAfter]
  by_cases hDiv : p ∣ q + 1
  · obtain ⟨a, j, ha, haHi, hj, hEq⟩ :=
      supplies_first_shape hP E hm4 he4 hb hCore hp hpFar hq hqOut hFactors hHi hDiv
    have hPair : p = 574669824898593973831 ∧ q = 1149339649797187947661 := by
      simpa [pairCandidates] using pair_cases hb hpFar (hP q hq).1 ha haHi hj hEq hpq hHi
    exact Finset.mem_union_right _ (by simp [hPair.1, hPair.2])
  apply Finset.mem_union_left
  have hqCore : q ∉ coreWith2179742219647188991 b := fun h => hqOut (Finset.mem_insert_of_mem h)
  have hFactorsCore : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 →
      r ∈ coreWith2179742219647188991 b := by
    intro r hrP hrTwo hrEleven hrDvd
    rcases Finset.mem_insert.mp (hFactors r hrP hrTwo hrEleven hrDvd) with rfl | hrIn
    · exact (hDiv hrDvd).elim
    · exact hrIn
  obtain ⟨a, j, d, ha, hd, hEq⟩ :=
    Erdos1052Z11SecondCoreMultiplier.shape_in_multipliers hP E hm4 he4 hb hCore
      hq hqCore hFactorsCore hHi
  have hqList := second_candidate_cases hb (hP q hq).1 ha hd hEq
    ((by decide : 58922351164924629224 ≤ 900000000000000000000).trans hLo) hHi
  refine Finset.mem_filter.mpr ⟨hqList, hDiv, ?_⟩
  intro r hr hBoth
  obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
  obtain ⟨hrPrime, hrTwo⟩ := hP r (hCore (hFree hr))
  have hrEleven : r ≠ 11 := fun eq => hNoEleven (eq ▸ hr)
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  exact hpq.ne (hUnique r hrPrime hrTwo (by simpa using hrEleven) p hp q hq hBoth.1 hBoth.2)

end OMA.Erdos1052Z11FarRootsAfterFirst
