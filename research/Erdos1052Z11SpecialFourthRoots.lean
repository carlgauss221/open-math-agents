import Erdos1052Z11SupportedAfterFarInserts
import Erdos1052Z11SpecialThirdRootExclusions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialFourthRoots

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11SpecialThirdCompanions (no_source_of_special)
open OMA.Erdos1052Z11SupportedAfterFarInserts (supported_cases_after_far_inserts)
open private special_source_cases from Erdos1052Z11SpecialThirdRootExclusions

/-- A successor above the distinguished prime and below the far cutoff can
use only the original core for its prime factors apart from 2 and 11. -/
theorem root_factors_in_original_core {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hUP : U ⊆ P) (hUFar : U ⊆ farCandidates b)
    (hx : x ∈ P \ insert 1149339649797187947661 (coreWith2179742219647188991 b ∪ U))
    (hBelow : ∀ u ∈ U, u < x)
    (hFactors : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 →
      t ∈ insert 1149339649797187947661 (coreWith2179742219647188991 b ∪ U))
    (hxLo : 1149339649797187947661 < x) (hxHi : x < 6700000000000000000000) :
    (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 → t ∈ coreWith2179742219647188991 b) ∧
      x ∈ secondCandidates b := by
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
  have hNoSource : ¬ 1149339649797187947661 ∣ x + 1 := by
    intro hDiv
    rcases special_source_cases hxPrime hxTwo hxHi hDiv with hEq | hEq
    · exact no_source_of_special (a := 1) (j := 0) hxPrime (by decide) hEq hxHi
    · exact no_source_of_special (a := 2) (j := 0) hxPrime (by decide) hEq hxHi
  have hSupport : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 →
      t ∈ coreWith2179742219647188991 b ∪ U := by
    intro t htPrime htTwo htEleven htDiv
    exact (Finset.mem_insert.mp (hFactors t htPrime htTwo htEleven htDiv)).resolve_left
      (fun hEq => hNoSource (hEq ▸ htDiv))
  have hxOutside : x ∉ coreWith2179742219647188991 b ∪ U :=
    fun h => hxOut (Finset.mem_insert_of_mem h)
  have hxFloor : 58922351164924629224 ≤ x :=
    (by decide : 58922351164924629224 ≤ 1149339649797187947661).trans hxLo.le
  obtain ⟨hCandidate, hSupplies⟩ :=
    supported_cases_after_far_inserts hP E hm4 he4 hb hCore hUP hUFar
      hxP hxOutside hBelow hSupport hxFloor hxHi
  refine ⟨?_, (Finset.mem_insert.mp hCandidate).resolve_left hxLo.ne'⟩
  intro t htPrime htTwo htEleven htDiv
  exact (Finset.mem_union.mp (hSupport t htPrime htTwo htEleven htDiv)).resolve_right
    (fun htU => hxLo.ne' (hSupplies ⟨t, htU, htDiv⟩).1)

end OMA.Erdos1052Z11SpecialFourthRoots
