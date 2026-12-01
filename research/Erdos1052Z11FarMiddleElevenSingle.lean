import Erdos1052Z11FarHighBinaryClosure
import Erdos1052Z11FarMiddleElevenCatalog
import Erdos1052Z11FarMiddleElevenShapeCheck
import Erdos1052Z11FarMiddleElevenComposite
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarMiddleElevenBaseChecks
import Erdos1052Z11FarMiddleElevenNestedCoreChecks
import Erdos1052Z11FarMiddleElevenSharedCatalogChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarMiddleElevenSingle

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarMiddleElevenCatalog (farMiddleElevenHalfIndices core45_eleven_half_mem_at_most_2842)
open OMA.Erdos1052Z11FarMiddleElevenShapeCheck (upperMiddleElevenHalfIndices)
open OMA.Erdos1052Z11FarMiddleElevenComposite (far_middle_upper_eleven_seed_not_prime)
open OMA.Erdos1052Z11FarShortElevenComposite (farShortElevenRefinedHalves)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (FarShortPrimeSmallSeedShape core45_far_small_eleven_seed_shape_with_prime_predecessor)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarHighBinaryClosure (core45_far_no_single_large_eleven_of_refined_half)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

open OMA.Erdos1052Z11FarMiddleElevenBaseChecks (far_middle_eleven_base_shape_not_dvd)
open OMA.Erdos1052Z11FarMiddleElevenNestedKernel
  (far_middle_eleven_nested_shape_not_dvd_of_checks nested_core_checks nested_catalog_checks)

set_option maxRecDepth 18000
set_option exponentiation.threshold 400
set_option maxHeartbeats 10000000

private theorem middle_catalog_split :
    farMiddleElevenHalfIndices = farShortElevenRefinedHalves ++ upperMiddleElevenHalfIndices := by
  decide +kernel

/-- No checked small successor shape divides the eleven seed at these five half-indices. -/
theorem far_middle_upper_eleven_small_shape_not_dvd {b t q : ℕ} (hb : b ∈ partners)
    (ht : t ∈ upperMiddleElevenHalfIndices) (hLo : 58922351164924629223 ≤ q)
    (hHi : q ≤ 10 ^ 34) (hOrder : 4 * t ∣ q - 1) (hShape : FarShortPrimeSmallSeedShape b q) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨j, M, hj, hq, hBase | hLater⟩ := hShape
  · exact far_middle_eleven_base_shape_not_dvd hb ht hBase hj hLo hHi hOrder hq
  · exact far_middle_eleven_nested_shape_not_dvd_of_checks
      (nested_core_checks hb) (nested_catalog_checks hb) ht hLater hj hLo hHi hOrder hq

private theorem no_single_large_eleven_of_upper_half {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → E.card = 1 → t.Prime → t ∈ upperMiddleElevenHalfIndices → False := by
  intro P T G e t Y E hCount hE htPrime htMem
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let A := S.filter (fun p => p ∣ Y)
  have heEq : e = 2 * t := by
    dsimp only [t, e]
    omega
  have hYComposite : ¬ Y.Prime := by
    dsimp only [Y]
    rw [heEq]
    exact far_middle_upper_eleven_seed_not_prime htMem
  have hRange : ∀ t ∈ upperMiddleElevenHalfIndices, 191 ≤ t ∧ t < 59244 := by
    decide +kernel
  obtain ⟨htLo, htHi⟩ := hRange t htMem
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  obtain ⟨_, _, hY, hRaw, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hy
  change Y = (∏ q ∈ A, q) * y at hY
  change 1 + 11 ^ e = 122 * (∏ q ∈ A, q) * y at hRaw
  have hyG := Finset.mem_of_mem_filter _ hy
  have hyT := Finset.mem_of_mem_filter _ hyG
  have hyP := (Finset.mem_sdiff.mp hyT).1
  have hyPrime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hyP))
  have hANonempty : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.prod_empty, one_mul] at hY
    exact hYComposite (hY.symm ▸ hyPrime)
  obtain ⟨q, hq⟩ := hANonempty
  have hqData : q ∈ S ∧ q ∣ Y := Finset.mem_filter.mp hq
  obtain ⟨hqLo, hqHi, hqOrder, hqShape⟩ := core45_far_small_eleven_seed_shape_with_prime_predecessor
    h hS hm4 he4 hb hCore hAbsent htPrime htLo htHi hCount hqData.1 hqData.2
  have hNormalized : 122 * Y = 1 + 11 ^ e := by rw [hY, ← mul_assoc, hRaw]
  have hqRaw := hqData.2.trans (dvd_mul_left Y 122)
  rw [hNormalized, heEq] at hqRaw
  exact (far_middle_upper_eleven_small_shape_not_dvd hb htMem hqLo hqHi hqOrder hqShape) hqRaw

/-- The normalized eleven seed is too large to be supported by the small exteriors alone. -/
theorem core45_far_eleven_support_pos {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → 0 < E.card := by
  intro P T G e Y E hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have heLo : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYBig : 10 ^ 284 < Y := by
    dsimp only [Y]
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
    have hComp : (10 ^ 284 + 1) * (122 : ℕ) ≤ 11 ^ 382 := by decide +kernel
    exact (hComp.trans (Nat.pow_le_pow_right (by decide) heLo)).trans (Nat.le_add_left _ 1)
  obtain ⟨y, hy, hyY⟩ := exists_factor_outside_prefix (show S ⊆ T from Finset.filter_subset _ _)
    hPrimeT hY (hSProd.trans_lt hYBig)
  have hyG : y ∈ G := by
    obtain ⟨hyT, hyOut⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_filter.mpr ⟨hyT, lt_of_not_ge fun hyLo => hyOut (Finset.mem_filter.mpr ⟨hyT, hyLo⟩)⟩
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyG, hyY⟩⟩

/-- The normalized eleven seed has at least two large exterior prime divisors
when the eleven exponent is in the refined middle window. -/
theorem core45_far_two_large_eleven_of_le_2842 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → e ≤ 2842 → 2 ≤ E.card := by
  intro P T G e Y E hCount heHi
  have hEPos : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  by_contra! hTooFew
  have hECard : E.card = 1 := by omega
  obtain ⟨htPrime, htMem⟩ := core45_eleven_half_mem_at_most_2842 h hS hm4 he4 hb hCore heHi
  rw [middle_catalog_split, List.mem_append] at htMem
  exact htMem.elim
    (core45_far_no_single_large_eleven_of_refined_half h hS hm4 he4 hb hCore hAbsent hCount hECard htPrime)
    (no_single_large_eleven_of_upper_half h hS hm4 he4 hb hCore hAbsent hCount hECard htPrime)

#print axioms far_middle_upper_eleven_small_shape_not_dvd
#print axioms core45_far_eleven_support_pos
#print axioms core45_far_two_large_eleven_of_le_2842

end OMA.Erdos1052Z11FarMiddleElevenSingle
