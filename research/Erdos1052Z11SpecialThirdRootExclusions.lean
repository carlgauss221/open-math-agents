import Erdos1052Z11SupplyingPairCaps
import Erdos1052Z11SuppliesFirstShape
import Erdos1052Z11SuppliesFirstSieve
import Erdos1052Z11SpecialThirdCompanions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialThirdRootExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupplyingPairCaps (extendedCore)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SuppliesFirstShape (supplies_first_shape)
open OMA.Erdos1052Z11SuppliesFirstSieve (pair_cases)
open OMA.Erdos1052Z11SpecialThirdCompanions (no_source_of_special)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117

private theorem special_source_cases {x : ℕ} (hx : x.Prime) (hxTwo : x ≠ 2)
    (hHi : x < 6700000000000000000000) (hDiv : 1149339649797187947661 ∣ x + 1) :
    x + 1 = 2 * 1149339649797187947661 ∨ x + 1 = 4 * 1149339649797187947661 := by
  have hTwo := two_dvd_succ (hx.odd_of_ne_two hxTwo)
  have hCoprime : Nat.Coprime 2 1149339649797187947661 := Nat.coprime_two_left.mpr (by decide)
  obtain ⟨k, hk⟩ := hCoprime.mul_dvd_of_dvd_of_dvd hTwo hDiv
  have hPos : 0 < k := by
    by_contra! h
    have hkZero := Nat.eq_zero_of_le_zero h
    simp [hkZero] at hk
  have hBound : k ≤ 2 := by
    by_contra! h
    have hUpper : x + 1 ≤ 6700000000000000000000 := Nat.succ_le_of_lt hHi
    rw [hk] at hUpper
    have hTooLarge := (Nat.mul_le_mul_left (2 * 1149339649797187947661)
      (show 3 ≤ k from h)).trans hUpper
    exact (by decide : ¬ (2 * 1149339649797187947661) * 3 ≤ 6700000000000000000000) hTooLarge
  rcases hBound.eq_or_lt with rfl | hLt
  · exact Or.inr hk
  · have hkOne : k = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hLt) hPos
    exact Or.inl (by simpa only [hkOne, Nat.mul_one] using hk)

/-- Within the third-prime window, no inserted prime can divide an exterior successor. -/
theorem root_factors_in_original_core {m e b t x : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hU : insert t (extendedCore b) ⊆ P)
    (htFar : t ∈ farCandidates b) (htNe : t ≠ 574669824898593973831)
    (htHi : t < 900000000000000000000) (hx : x ∈ P \ insert t (extendedCore b))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ insert t (extendedCore b))
    (hLo : 1149339649797187947662 ≤ x) (hHi : x < 6700000000000000000000) :
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ coreWith2179742219647188991 b := by
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
  have hA : 574669824898593973831 ∈ insert t (extendedCore b) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hR : 1149339649797187947661 ∈ insert t (extendedCore b) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hNoA : ¬ 574669824898593973831 ∣ x + 1 := by
    intro hADiv
    have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
    obtain ⟨hAPrime, hATwo⟩ := hP 574669824898593973831 (hU hA)
    have hEq := hUnique 574669824898593973831 hAPrime hATwo (by decide)
      x hxP 1149339649797187947661 (hU hR) hADiv ⟨2, by decide⟩
    exact hxOut (hEq.symm ▸ hR)
  have hNoR : ¬ 1149339649797187947661 ∣ x + 1 := by
    intro hDiv
    rcases special_source_cases hxPrime hxTwo hHi hDiv with hEq | hEq
    · exact no_source_of_special (a := 1) (j := 0) hxPrime (by decide) hEq hHi
    · exact no_source_of_special (a := 2) (j := 0) hxPrime (by decide) hEq hHi
  have hFactors' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 →
      r ∈ insert t (coreWith2179742219647188991 b) := by
    intro r hrPrime hrTwo hrEleven hrDiv
    rcases Finset.mem_insert.mp (hFactors r hrPrime hrTwo hrEleven hrDiv) with rfl | hrExtended
    · exact Finset.mem_insert_self _ _
    change r ∈ insert 1149339649797187947661
      (insert 574669824898593973831 (coreWith2179742219647188991 b)) at hrExtended
    rcases Finset.mem_insert.mp hrExtended with rfl | hrA
    · exact (hNoR hrDiv).elim
    rcases Finset.mem_insert.mp hrA with rfl | hrCore
    · exact (hNoA hrDiv).elim
    · exact Finset.mem_insert_of_mem hrCore
  have hxOut' : x ∉ insert t (coreWith2179742219647188991 b) := by
    intro hxInside
    apply hxOut
    rcases Finset.mem_insert.mp hxInside with rfl | hxCore
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxCore))
  have hNoT : ¬ t ∣ x + 1 := by
    intro htDiv
    have htP : t ∈ P := hU (Finset.mem_insert_self _ _)
    have htX : t < x := htHi.trans_le ((by decide : 900000000000000000000 ≤ 1149339649797187947662).trans hLo)
    obtain ⟨a, j, ha, haHi, hj, hEq⟩ :=
      supplies_first_shape hP E hm4 he4 hb hCore htP htFar hxP hxOut' hFactors' hHi htDiv
    have hPair := pair_cases hb htFar hxPrime ha haHi hj hEq htX hHi
    exact htNe (congrArg Prod.fst (Finset.mem_singleton.mp hPair))
  intro r hrPrime hrTwo hrEleven hrDiv
  exact (Finset.mem_insert.mp (hFactors' r hrPrime hrTwo hrEleven hrDiv)).resolve_left
    (fun hEq => hNoT (hEq ▸ hrDiv))

end OMA.Erdos1052Z11SpecialThirdRootExclusions
