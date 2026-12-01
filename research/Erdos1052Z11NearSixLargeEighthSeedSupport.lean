import Erdos1052Z11NearSixLargeSevenSmallWeight
import Erdos1052Z11NearSixthCorePrimeCatalog
import Erdos1052Z11NearSixthSourcePrimeCatalog
import Erdos1052Z11NearSeventhCorePrimeCatalog
import Erdos1052Z11NearSeventhSourcePrimeCatalog
import Erdos1052Z11NearSeventhMixedPrimeCatalog
import Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
import Erdos1052Z11NearGroupedSixthCoreMultipliers
import Erdos1052Z11NearLastSmallSeedSuccessor
import Erdos1052Z11NearNoSmallSeedAtEighteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeEighthSeedSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSixLargeSevenSmallWeight (NearSixthCataloguedSuccessor)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeTree nearFivePrimeList nearSixPrimeList
    near_five_prime_list_subset_six near_six_prime_tree_valid)
open OMA.Erdos1052Z11NearSixthCorePrimeCatalog (near_sixth_core_candidate_mem)
open OMA.Erdos1052Z11NearSixthSourcePrimeCatalog (near_sixth_source_candidate_mem)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearSeventhCorePrimeCatalog (near_seventh_core_candidate_mem)
open OMA.Erdos1052Z11NearSeventhSourcePrimeCatalog (near_seventh_source_candidate_mem)
open OMA.Erdos1052Z11NearSeventhMixedPrimeCatalog (near_seventh_mixed_candidate_mem)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_seventh_successor_shape)
open OMA.Erdos1052Z11NearEightCatalogData (near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (lastSmallSuccessorCap near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearLastSmallParentProducts
  (lastSmallParentList near_last_parent_mem near_last_small_parent_product_mem)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedCheck)
open private last_rows_checked from Erdos1052Z11NearNoSmallSeedAtEighteen

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

private theorem before_sixth_rows_covered {b c : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (beforeSixthList b c).all nearFivePrimeTree.contains = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals decide +kernel

private theorem before_sixth_mem_five {b c x : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x ∈ beforeSixthTable b c) :
    x ∈ nearFivePrimeList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp (before_sixth_rows_covered hb hc)
    x (List.mem_toFinset.mp hx))

/-- Every prime covered by the seven-exterior certificate lies in the
close set or in the common catalog of earlier exterior primes. -/
theorem near_seven_catalogued_prime_mem_six {b c x : ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hp : x.Prime) (hHi : x < (2 : ℕ) ^ 96)
    (hShape : (x = c ∨ x ∈ beforeSixthTable b c) ∨
      (58922351164924629223 ≤ x ∧ NearSixthCataloguedSuccessor b c x)) :
    x = c ∨ x ∈ nearSixPrimeList := by
  rcases hShape with (rfl | hEarly) | ⟨hLo, hForm⟩
  · exact Or.inl rfl
  · exact Or.inr (near_five_prime_list_subset_six x (before_sixth_mem_five hb hc hEarly))
  · have hxHi := hHi.trans (by decide +kernel : (2 : ℕ) ^ 96 < 10 ^ 29)
    rcases hForm with ⟨a, j, F, ha, hj, hF, hCard, hEq⟩ | ⟨a, j, d, ha, hj, hd, hEq⟩
    · have hHead : 2 ≤ (2 : ℕ) ^ a * 11 ^ j :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      have hProd : 2 * (∏ d ∈ F, d) ≤ 10 ^ 29 := by
        calc
          _ ≤ (2 ^ a * 11 ^ j) * ∏ d ∈ F, d := Nat.mul_le_mul_right _ hHead
          _ = x + 1 := hEq.symm
          _ ≤ _ := Nat.succ_le_of_lt hxHi
      exact Or.inr (near_sixth_core_candidate_mem hb hc hp hLo hxHi ha hj
        (near_grouped_sixth_core_multiplier_mem hb hc hF hCard hProd) hEq)
    · exact Or.inr (near_sixth_source_candidate_mem hp hLo hxHi
        (before_sixth_mem_five hb hc hd) ha hj hEq)

/-- Embed the prefix in the larger catalog used by the successor checks. -/
theorem near_seven_catalogued_prime_mem {b c x : ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hp : x.Prime) (hHi : x < (2 : ℕ) ^ 96)
    (hShape : (x = c ∨ x ∈ beforeSixthTable b c) ∨
      (58922351164924629223 ≤ x ∧ NearSixthCataloguedSuccessor b c x)) :
    x ∈ closePrimes ∨ x ∈ nearNinePrimeList := by
  rcases near_seven_catalogued_prime_mem_six hb hc hp hHi hShape with rfl | hSix
  · exact Or.inl hc
  · exact Or.inr (near_eight_prime_list_subset_nine x
      (near_seven_prime_list_subset_eight x (near_six_prime_list_subset_seven x hSix)))

/-- The next minimum belongs to the seventh catalog after the
close prime and six catalogued exteriors. -/
theorem near_eighth_candidate_mem_of_catalogued_minimum
    {m e b c v : ℕ} {P U : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hCatalog : ∀ p ∈ U, p ∈ nearSixPrimeList)
    (hv : v ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hvMin : ∀ p ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), v ≤ p)
    (hvLo : 58922351164924629223 ≤ v) (hvHi : v < 1191 * 10 ^ 27) :
    v ∈ nearSevenPrimeList := by
  have hUFloor (p : ℕ) (hp : p ∈ U) : 41000000000000000000 ≤ p :=
    (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      ((CoreTree.valid_spec near_six_prime_tree_valid).2.2 p (hCatalog p hp)).1
  have hvPrime := (hP v (Finset.mem_sdiff.mp hv).1).1
  rcases near_sixteen_seventh_successor_shape hP E hm4 he4 hb hc hD hU hUFloor hv hvMin hvHi with
    ⟨a,j,F,ha,_,hj,hF,hCard,hEq⟩ | ⟨a,j,d,ha,_,hj,hd,hEq⟩ | ⟨a,j,d,f,ha,_,hj,hd,hf,hfHi,hEq⟩
  · exact near_seventh_core_candidate_mem hb hc hvPrime hvLo hvHi ha hj hF hCard hEq
  · exact near_seventh_source_candidate_mem hvPrime hvLo hvHi (hCatalog d hd) ha hj hEq
  · exact near_seventh_mixed_candidate_mem hb hc hvPrime hvLo hvHi
      (hCatalog d hd) hf hfHi ha hj hEq

/-- The checked last-small rows apply to any prime with the same
catalogued successor support. -/
theorem near_last_small_check_of_supported_shape {b c q : ℕ} {V F : Finset ℕ} {j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hq : q.Prime) (hqHi : q ≤ 10 ^ 45)
    (hCatalog : ∀ d ∈ V, d ∈ closePrimes ∨ d ∈ nearNinePrimeList)
    (hj : j ≤ 42) (hF : F ⊆ availableFactors b c ∪ V)
    (hCard : (F ∩ V).card ≤ 2) (hShape : q + 1 = 2 * 11 ^ j * ∏ d ∈ F, d) :
    nearLastSmallSeedCheck q = true := by
  let H := F ∩ V
  let A := F \ V
  have hCoreFactors : A ⊆ availableFactors b c := fun d hd =>
    (Finset.mem_union.mp (hF (Finset.mem_sdiff.mp hd).1)).resolve_right
      (Finset.mem_sdiff.mp hd).2
  have hEarlier (d : ℕ) (hd : d ∈ H) : d ∈ lastSmallParentList :=
    near_last_parent_mem (hCatalog d (Finset.mem_inter.mp hd).2)
  have hDisj : Disjoint A H := Finset.disjoint_left.mpr
    (fun d hdA hdH => (Finset.mem_sdiff.mp hdA).2 (Finset.mem_inter.mp hdH).2)
  have hUnion : A ∪ H = F := by
    ext x
    simp only [A, H, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      by_cases hxV : x ∈ V
      · exact Or.inr ⟨hx, hxV⟩
      · exact Or.inl ⟨hx, hxV⟩
  have hProd : (∏ d ∈ F, d) = (∏ d ∈ A, d) * ∏ d ∈ H, d := by
    rw [← hUnion, Finset.prod_union hDisj]
  let M := 2 * 11 ^ j * ∏ d ∈ A, d
  let D := ∏ d ∈ H, d
  have hEq : q + 1 = M * D := by
    rw [hShape, hProd]
    simp only [M, D, mul_assoc]
  have hCap : M * D ≤ lastSmallSuccessorCap := by
    rw [← hEq]
    exact Nat.add_le_add_right hqHi 1
  have hMpos : 0 < M := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hEq
    omega
  have hDpos : 0 < D := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hEq
    omega
  have hM := near_last_small_multiplier_mem hb hc hCoreFactors
    ((Nat.le_mul_of_pos_right M hDpos).trans hCap)
  have hD := near_last_small_parent_product_mem hMpos hEarlier hCard hCap
  have hEq' : M * D - 1 = q := by omega
  simpa only [hEq'] using last_rows_checked hb hc j hj M hM D hD (hEq'.symm ▸ hq)

#print axioms near_seven_catalogued_prime_mem_six
#print axioms near_seven_catalogued_prime_mem
#print axioms near_eighth_candidate_mem_of_catalogued_minimum
#print axioms near_last_small_check_of_supported_shape

end OMA.Erdos1052Z11NearSixLargeEighthSeedSupport
