import Erdos1052Z11NearShortNinthAndConflict
import Erdos1052Z11NearFifthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTinyExteriorAt2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)
open OMA.Erdos1052Z11NearFifthCandidateCases (near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_ninth_successor_shape)
open OMA.Erdos1052Z11NearNinthCorePrimeCatalog (near_ninth_core_candidate_mem)
open OMA.Erdos1052Z11NearNinthSourcePrimeCatalog (near_ninth_source_candidate_mem)
open OMA.Erdos1052Z11NearNinthMixedPrimeCatalog (near_ninth_mixed_candidate_mem)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private close_mem_exterior from Erdos1052Z11NearSevenSmallExteriorProduct
open private near_eight_mem_of_short_nine from Erdos1052Z11NearShortNinthAndConflict

/-- Every exterior below `10^30` is the close prime or occurs in
the near exterior catalogue. Induction uses all earlier exterior primes. -/
theorem core45_near_exterior_mem_eight_below_1e30 {n b c x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    x ∈ T → x < 10 ^ 30 → x = c ∨ x ∈ nearEightPrimeList := by
  intro P T hx hSmall
  by_cases hxClose : x = c
  · exact Or.inl hxClose
  right
  let C := coreWith2179742219647188991 b
  let D := insert c C
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hcT : c ∈ T := close_mem_exterior h hb hc hcD
  have hDP : D ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hcT).1 hCP
  obtain ⟨first, _, _, _, _, _, _, _, _, _, hFirst, _, _, _, _, _, _, _, _, _, _, hMin, _⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  change ∀ d ∈ P \ D, first ≤ d at hMin
  have hFloor (d : ℕ) (hd : d ∈ P \ D) : 58922351164924629223 ≤ d :=
    (near_first_candidate_floor hb hc hFirst).trans (hMin d hd)
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hx
  have hxD : x ∈ P \ D := Finset.mem_sdiff.mpr ⟨hxP, fun hd =>
    (Finset.mem_insert.mp hd).elim hxClose hxC⟩
  suffices ∀ z ∈ P \ D, z < 10 ^ 30 → z ∈ nearEightPrimeList from this x hxD hSmall
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz hzSmall
    let U := (P \ D).filter (fun d => d < z)
    have hUP : U ⊆ P \ D := Finset.filter_subset _ _
    have hUFloor (d : ℕ) (hd : d ∈ U) : 41000000000000000000 ≤ d :=
      (by decide : 41000000000000000000 ≤ 58922351164924629223).trans (hFloor d (hUP hd))
    have hzTail : z ∈ P \ (D ∪ U) := by
      obtain ⟨hzP, hzD⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hzP, fun hMem =>
        (Finset.mem_union.mp hMem).elim hzD (fun hzU => Nat.lt_irrefl z (Finset.mem_filter.mp hzU).2)⟩
    have hzMin (d : ℕ) (hd : d ∈ P \ (D ∪ U)) : z ≤ d := by
      obtain ⟨hdP, hdDU⟩ := Finset.mem_sdiff.mp hd
      by_contra! hdLt
      have hdD : d ∉ D := fun hdD => hdDU (Finset.mem_union_left U hdD)
      exact hdDU (Finset.mem_union_right D
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hdP, hdD⟩, hdLt⟩))
    have hzPrime := (hP z (Finset.mem_sdiff.mp hz).1).1
    have hzFloor := hFloor z hz
    have hzHi : z < 5 * 10 ^ 37 + 15 := hzSmall.trans (by decide)
    have hEarlier (d : ℕ) (hd : d ∈ U) : d ∈ nearEightPrimeList := by
      obtain ⟨hdD, hdz⟩ := Finset.mem_filter.mp hd
      exact ih d hdz hdD (hdz.trans hzSmall)
    apply near_eight_mem_of_short_nine
    · rcases near_sixteen_ninth_successor_shape hP E hm4 he4 hb hc hDP hUP hUFloor
        hzTail hzMin (hzHi.trans (by decide)) with
        ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
      · exact near_ninth_core_candidate_mem hb hc hzPrime hzFloor hzHi ha hj hF hCard hShape
      · exact near_ninth_source_candidate_mem hzPrime hzFloor hzHi (hEarlier d hd) ha hj hShape
      · exact near_ninth_mixed_candidate_mem hb hc hzPrime hzFloor hzHi
          (hEarlier d hd) hf hfHi ha hj hShape
    · exact hzSmall

/-- The near catalogue covers the initial odd-part cutoff. -/
theorem core45_near_tiny_exterior_at_2446 {n b c x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    x ∈ T → x ≤ 4 * 10 ^ 26 → x = c ∨ x ∈ nearEightPrimeList := by
  intro _ _ hx hSmall
  exact core45_near_exterior_mem_eight_below_1e30 h hS hm4 he4 hb hCore hc hcD hx
    (hSmall.trans_lt (by decide))

#print axioms core45_near_exterior_mem_eight_below_1e30

#print axioms core45_near_tiny_exterior_at_2446

end OMA.Erdos1052Z11NearTinyExteriorAt2446
