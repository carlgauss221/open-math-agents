import Erdos1052Z11SupportedAfterFarInserts
import Erdos1052Z11FourthHighCoreSieve
import Erdos1052Z11FourthHighSourceShape
import Erdos1052Z11FourthHighSourceSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthRootWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FourthCoreMultiplier (shape_in_high_multipliers)
open OMA.Erdos1052Z11FourthHighCoreSieve (highCoreCandidates high_candidate_cases)
open OMA.Erdos1052Z11FourthHighSourceShape (high_source_shape)
open OMA.Erdos1052Z11FourthHighSourceSieve (high_source_cases)
open OMA.Erdos1052Z11SupportedAfterFarInserts (supported_cases_after_far_inserts)
open private far_floor from Erdos1052Z11SuppliesFirstShape

/-- The low and high sieves cover the root window, including the sole high
possibility whose successor is divisible by a previous far prime. -/
theorem root_mem_window_candidates {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hUP : U ⊆ P) (hUFar : U ⊆ farCandidates b)
    (hUHi : ∀ t ∈ U, t < 200000000000000000000)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 →
      t ∈ coreWith2179742219647188991 b ∪ U)
    (hxLo : 4700000000000000000000 ≤ x) (hxHi : x < 200000000000000000000000) :
    x ∈ secondCandidates b ∪ highCoreCandidates b ∪ ({57036999860165631842623} : Finset ℕ) := by
  have hxPrime := (hP x hxP).1
  by_cases hxLow : x < 6700000000000000000000
  · have hBelow (t : ℕ) (ht : t ∈ U) : t < x :=
      (hUHi t ht).trans_le ((by decide : 200000000000000000000 ≤ 4700000000000000000000).trans hxLo)
    have hxFloor : 58922351164924629224 ≤ x :=
      (by decide : 58922351164924629224 ≤ 4700000000000000000000).trans hxLo
    have hxThird := (supported_cases_after_far_inserts hP E hm4 he4 hb hCore hUP hUFar
      hxP hxOut hBelow hFactors hxFloor hxLow).1
    have hxNe : x ≠ 1149339649797187947661 :=
      ((by decide : 1149339649797187947661 < 4700000000000000000000).trans_le hxLo).ne'
    exact Finset.mem_union_left _
      (Finset.mem_union_left _ ((Finset.mem_insert.mp hxThird).resolve_left hxNe))
  · have hxHigh : 6700000000000000000000 ≤ x := Nat.le_of_not_gt hxLow
    by_cases hSource : ∃ t ∈ U, t ∣ x + 1
    · obtain ⟨t, ht, htDiv⟩ := hSource
      have hUFloor (u : ℕ) (hu : u ∈ U) : 58922351164924629223 ≤ u :=
        far_floor b hb u (hUFar hu)
      obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
        high_source_shape hP E hm4 he4 hb hCore hUP hUFloor hxP hxOut hFactors hxHi ht htDiv
      have hxEq := (high_source_cases hb (hUFar ht) (hUHi t ht) haLo haHi hj hEq hxHigh hxHi hxPrime).2
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxEq)
    · have hxOutCore : x ∉ coreWith2179742219647188991 b :=
        fun h => hxOut (Finset.mem_union_left U h)
      have hCoreFactors (t : ℕ) (htPrime : t.Prime) (htTwo : t ≠ 2) (htEleven : t ≠ 11)
          (htDiv : t ∣ x + 1) : t ∈ coreWith2179742219647188991 b :=
        (Finset.mem_union.mp (hFactors t htPrime htTwo htEleven htDiv)).resolve_right
          (fun htU => hSource ⟨t, htU, htDiv⟩)
      obtain ⟨a, j, d, ha, hd, hEq⟩ :=
        shape_in_high_multipliers hP E hm4 he4 hb hCore hxP hxOutCore hCoreFactors hxHi
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (high_candidate_cases hb hxPrime ha hd hEq hxHigh hxHi))

end OMA.Erdos1052Z11FourthRootWindow
