import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarLateSuccessorShapes
import Erdos1052Z11FarLateCoreMultipliers
import Erdos1052Z11FarNinthCorePrimeCatalog
import Erdos1052Z11FarNinthSourcePrimeCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTinyExteriorAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarLateSuccessorShapes (far_late_successor_shape)
open OMA.Erdos1052Z11FarLateCoreMultipliers (far_late_core_multiplier_mem)
open OMA.Erdos1052Z11FarNinthCorePrimeCatalog (far_ninth_core_candidate_mem)
open OMA.Erdos1052Z11FarNinthSourcePrimeCatalog (far_ninth_source_candidate_mem)
open OMA.Erdos1052Z11FarNineCatalogData (farEighthPrimeList farEighthPrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free_lower from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private two_le_successor_coefficient from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private theorem far_eight_mem_of_nine_through_4e26 {x : ℕ}
    (hx : x ∈ farNinePrimeList) (hBound : x ≤ 4 * 10 ^ 26) : x ∈ farEighthPrimeList := by
  have hCheck : farNinePrimeList.all (fun d =>
      if d ≤ 4 * 10 ^ 26 then farEighthPrimeTree.contains d else true) = true := by
    decide +kernel
  have hRow := List.all_eq_true.mp hCheck x hx
  exact CoreTree.mem_of_contains (by simpa only [if_pos hBound] using hRow)

/-- Every exterior prime through the cutoff belongs to the eight-prime
catalogue when both close primes are absent. This applies at every rank. -/
theorem core45_far_exterior_mem_eight_through_4e26 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ x ∈ T, x ≤ 4 * 10 ^ 26 → x ∈ farEighthPrimeList := by
  intro P T x
  let C := coreWith2179742219647188991 b
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor : ∀ p ∈ T, 58922351164924629223 ≤ p :=
    far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxT hxBound
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
    let U := T.filter (fun d => d < x)
    have hUP : U ⊆ P := fun _ hd => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1
    have hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d :=
      fun d hd => hFloor d (Finset.mem_filter.mp hd).1
    have hxOut : x ∉ C ∪ U := by
      intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hxC hx
      · exact (lt_irrefl x) (Finset.mem_filter.mp hx).2
    have hFactors (d : ℕ) (hdPrime : d.Prime) (hdTwo : d ≠ 2) (hdEleven : d ≠ 11)
        (hdDvd : d ∣ x + 1) : d ∈ C ∪ U := by
      by_cases hdC : d ∈ C
      · exact Finset.mem_union_left _ hdC
      · have hdP := (facts hP supported_eleven E).1 d hdPrime hdTwo
          (by simpa only [Finset.mem_singleton] using hdEleven) x hxP hdDvd
        have hdLt : d < x := by
          have hTwice := two_mul_le hdPrime hdTwo hxPrime hxTwo hdDvd
          have hxFloor := hFloor x hxT
          omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hdP, hdC⟩, hdLt⟩)
    have hxHi : x < 18 * 10 ^ 28 := hxBound.trans_lt (by decide +kernel)
    have hxSucc : x + 1 ≤ 18 * 10 ^ 28 := Nat.succ_le_of_lt hxHi
    apply far_eight_mem_of_nine_through_4e26 (hBound := hxBound)
    rcases far_late_successor_shape hP E hm4 he4 hb hCP hUP hUFloor
        hxP hxOut hFactors hxHi with hCoreCase | hSource | hMixed
    · obtain ⟨a, j, F, ha, hj, hF, hShape⟩ := hCoreCase
      have hMulBound : 2 * (∏ d ∈ F, d) ≤ 18 * (10 : ℕ) ^ 28 :=
        (Nat.mul_le_mul_right _ (two_le_successor_coefficient ha)).trans (hShape ▸ hxSucc)
      exact far_ninth_core_candidate_mem hb hxPrime (hFloor x hxT) hxHi ha hj
        (far_late_core_multiplier_mem hb hF hMulBound) hShape
    · obtain ⟨d, hd, a, j, ha, hj, hShape⟩ := hSource
      obtain ⟨hdT, hdLt⟩ := Finset.mem_filter.mp hd
      exact far_ninth_source_candidate_mem hxPrime (hFloor x hxT) hxHi
        (ih d hdLt hdT (hdLt.le.trans hxBound)) ha hj hShape
    · obtain ⟨d, hd, f, hf, hShape⟩ := hMixed
      have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hUFloor d hd))
        (free_lower b hb f hf)
      have hUpper : 2 * d * f ≤ 4 * 10 ^ 26 + 1 := hShape ▸ Nat.succ_le_succ hxBound
      exact False.elim ((by decide +kernel :
        ¬ 2 * 58922351164924629223 * 907039141 ≤ 4 * 10 ^ 26 + 1) (hLower.trans hUpper))

#print axioms core45_far_exterior_mem_eight_through_4e26

end OMA.Erdos1052Z11FarTinyExteriorAt2446
