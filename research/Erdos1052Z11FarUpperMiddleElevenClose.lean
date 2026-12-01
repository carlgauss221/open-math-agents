import Erdos1052Z11FarMiddleSmallElevenWindow
import Erdos1052Z11FarUpperMiddleElevenComposite
import Erdos1052Z11FarUpperMiddleElevenBaseChecks
import Erdos1052Z11FarUpperMiddleElevenNestedCoreChecks
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogChecks

namespace OMA.Erdos1052Z11FarUpperMiddleElevenClose

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarUpperMiddleElevenComposite
  (farUpperMiddleElevenHalfIndices core45_far_upper_middle_eleven_half_mem
    core45_far_upper_middle_eleven_seed_not_prime)
open OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks (far_upper_middle_eleven_base_shape_not_dvd)
open OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
  (far_upper_middle_eleven_nested_shape_not_dvd_of_checks nested_core_checks nested_catalog_checks)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (FarShortPrimeSmallSeedShape core45_far_small_eleven_seed_shape_with_prime_predecessor)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarMiddleSmallElevenWindow
  (core45_far_large_seed_counts_of_e_le_3642 core45_far_e_ge_2894_of_26530_le)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- The checked small-successor shapes supply no divisor at these nineteen half-indices. -/
theorem far_upper_middle_eleven_shape_not_dvd {b t q : ℕ} (hb : b ∈ partners)
    (ht : t ∈ farUpperMiddleElevenHalfIndices) (hLo : 58922351164924629223 ≤ q)
    (hHi : q ≤ 10 ^ 34) (hOrder : 4 * t ∣ q - 1) (hShape : FarShortPrimeSmallSeedShape b q) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨j, M, hj, hq, hBase | hLater⟩ := hShape
  · exact far_upper_middle_eleven_base_shape_not_dvd hb ht hBase hj hLo hHi hOrder hq
  · exact far_upper_middle_eleven_nested_shape_not_dvd_of_checks
      (nested_core_checks hb) (nested_catalog_checks hb) ht hLater hj hLo hHi hOrder hq

/-- In this exponent range a sole large eleven seed prime would require a forbidden small divisor. -/
theorem core45_far_no_single_large_eleven_of_2894_le_of_le_3642 {n b : ℕ}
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
    T.card ≤ 18 → 2894 ≤ e → e ≤ 3642 → E.card ≠ 1 := by
  intro P T G e Y E hCount heLo heHi hE
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let A := S.filter (fun p => p ∣ Y)
  let t := e / 2
  change e % 4 = 2 at he4
  have heEq : e = 2 * t := by dsimp only [t]; omega
  have htPrime : t.Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (heHi.trans_lt (by decide)) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have htMem : t ∈ farUpperMiddleElevenHalfIndices :=
    core45_far_upper_middle_eleven_half_mem h hS hm4 he4 hb hCore heLo heHi
  have hYComposite : ¬ Y.Prime :=
    core45_far_upper_middle_eleven_seed_not_prime h hS hm4 he4 hb hCore heLo heHi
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
  have htLo : 191 ≤ e / 2 := by omega
  have htHi : e / 2 < 59244 := by omega
  obtain ⟨hqLo, hqHi, hqOrder, hqShape⟩ := core45_far_small_eleven_seed_shape_with_prime_predecessor
    h hS hm4 he4 hb hCore hAbsent htPrime htLo htHi hCount hqData.1 hqData.2
  have hNormalized : 122 * Y = 1 + 11 ^ e := by rw [hY, ← mul_assoc, hRaw]
  have hqRaw := hqData.2.trans (dvd_mul_left Y 122)
  rw [hNormalized, heEq] at hqRaw
  exact (far_upper_middle_eleven_shape_not_dvd hb htMem hqLo hqHi hqOrder hqShape) hqRaw

/-- A binary exponent of at least 26530 is impossible when the eleven exponent is at most 3642. -/
theorem core45_far_m_le_26526_of_e_le_3642 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → n.factorization 11 ≤ 3642 → padicValNat 2 n ≤ 26526 := by
  intro P T hCount heHi
  by_contra! hm
  have hmLo : 26530 ≤ padicValNat 2 n := by omega
  have heLo := core45_far_e_ge_2894_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hmLo
  obtain ⟨_, hE, _⟩ := core45_far_large_seed_counts_of_e_le_3642
    h hS hm4 he4 hb hCore hAbsent hCount hmLo heHi
  exact core45_far_no_single_large_eleven_of_2894_le_of_le_3642
    h hS hm4 he4 hb hCore hAbsent hCount heLo heHi hE

/-- The first retained eleven exponent in the remaining upper binary window is at least 3722. -/
theorem core45_far_e_ge_3722_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 26530 ≤ padicValNat 2 n → 3722 ≤ n.factorization 11 := by
  intro P T hCount hm
  by_contra! he
  have htPrime : (n.factorization 11 / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (by omega) hComposite).1
    omega
  have htMem := core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore (by omega) htPrime
  have hGap : elevenHalfPrimesBelow15369.all (fun t => decide (t ≤ 1821 ∨ 1861 ≤ t)) = true := by
    decide +kernel
  have htCases := of_decide_eq_true (List.all_eq_true.mp hGap _ htMem)
  have heSmall : n.factorization 11 ≤ 3642 := by omega
  have hmSmall := core45_far_m_le_26526_of_e_le_3642 h hS hm4 he4 hb hCore hAbsent hCount heSmall
  omega

#print axioms far_upper_middle_eleven_shape_not_dvd
#print axioms core45_far_no_single_large_eleven_of_2894_le_of_le_3642
#print axioms core45_far_m_le_26526_of_e_le_3642
#print axioms core45_far_e_ge_3722_of_26530_le

end OMA.Erdos1052Z11FarUpperMiddleElevenClose
