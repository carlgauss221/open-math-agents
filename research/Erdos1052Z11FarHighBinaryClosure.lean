import Erdos1052Z11FarShortElevenRefinement
import Erdos1052Z11FarShortElevenPrimeSeedShapes
import Erdos1052Z11FarShortElevenBaseChecks
import Erdos1052Z11FarShortElevenSharedCatalogChecks
import Erdos1052Z11FarShortElevenNestedCoreChecks
import Erdos1052Z11FarSingleLargeElevenWeight

namespace OMA.Erdos1052Z11FarHighBinaryClosure

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinaryProfiles (core45_far_high_binary_counts_and_prime_halves)
open OMA.Erdos1052Z11FarShortElevenRefinement (core45_far_high_eleven_half_short_refined)
open OMA.Erdos1052Z11FarShortElevenComposite
  (farShortElevenRefinedHalves far_short_eleven_seed_not_prime)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (farShortElevenHalfIndices FarShortPrimeSmallSeedShape
    core45_far_small_eleven_seed_shape_with_prime_predecessor far_short_eleven_base_shape_not_dvd)
open OMA.Erdos1052Z11FarShortElevenPrimeNested
  (nested_core_checks nested_catalog_checks far_short_eleven_nested_shape_not_dvd_of_checks)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private theorem short_eleven_lists_agree :
    farShortElevenRefinedHalves = farShortElevenHalfIndices := by
  decide +kernel

private theorem no_single_large_eleven_of_small_seed_check {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hCheck : ∀ t ∈ farShortElevenHalfIndices, ∀ q,
      58922351164924629223 ≤ q → q ≤ 10 ^ 34 → 4 * t ∣ q - 1 →
      FarShortPrimeSmallSeedShape b q → ¬ q ∣ 1 + 11 ^ (2 * t)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → E.card = 1 → t.Prime → t ∈ farShortElevenRefinedHalves → False := by
  intro P T G e t Y E hCount hE htPrime htMem
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let A := S.filter (fun p => p ∣ Y)
  have heEq : e = 2 * t := by
    dsimp only [t, e]
    omega
  have hYComposite : ¬ Y.Prime := by
    dsimp only [Y]
    rw [heEq]
    exact far_short_eleven_seed_not_prime htMem
  have htLive : t ∈ farShortElevenHalfIndices := short_eleven_lists_agree ▸ htMem
  have hRange : ∀ t ∈ farShortElevenHalfIndices, 191 ≤ t ∧ t < 59244 := by
    decide +kernel
  obtain ⟨htLo, htHi⟩ := hRange t htLive
  change E.card = 1 at hE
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
    h hS hm4 he4 hb hCore hAbsent htPrime htLo htHi
    hCount hqData.1 hqData.2
  have hNormalized : 122 * Y = 1 + 11 ^ e := by
    rw [hY, ← mul_assoc, hRaw]
  have hqRaw := hqData.2.trans (dvd_mul_left Y 122)
  rw [hNormalized, heEq] at hqRaw
  exact (hCheck t htLive q hqLo hqHi hqOrder hqShape) hqRaw

/-- Every verified small successor shape is excluded for the thirteen half-indices. -/
theorem far_short_eleven_small_shape_not_dvd {b t q : ℕ} (hb : b ∈ partners)
    (ht : t ∈ farShortElevenHalfIndices) (hLo : 58922351164924629223 ≤ q)
    (hHi : q ≤ 10 ^ 34) (hOrder : 4 * t ∣ q - 1) (hShape : FarShortPrimeSmallSeedShape b q) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨j, M, hj, hq, hBase | hLater⟩ := hShape
  · exact far_short_eleven_base_shape_not_dvd hb ht hBase hj hLo hHi hOrder hq
  · exact far_short_eleven_nested_shape_not_dvd_of_checks
      (nested_core_checks hb) (nested_catalog_checks hb) ht hLater hj hLo hHi hOrder hq

/-- A single large eleven seed prime is impossible at any of the thirteen checked half-indices. -/
theorem core45_far_no_single_large_eleven_of_refined_half {n b : ℕ}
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
    T.card ≤ 18 → E.card = 1 → (e / 2).Prime → e / 2 ∈ farShortElevenRefinedHalves → False :=
  no_single_large_eleven_of_small_seed_check h hS hm4 he4 hb hCore hAbsent
    (fun _ ht _ => far_short_eleven_small_shape_not_dvd hb ht)

/-- The high binary window is impossible in either far profile with at most eighteen exteriors. -/
theorem core45_far_m_lt_48494_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → padicValNat 2 n < 48494 := by
  intro P T hCount
  by_contra! hm
  obtain ⟨_, hE, _, _, htPrime⟩ :=
    core45_far_high_binary_counts_and_prime_halves h hS hm4 he4 hb hCore hAbsent hCount hm
  have htMem := (core45_far_high_eleven_half_short_refined h hS hm4 he4 hb hCore hAbsent hCount hm).1
  exact core45_far_no_single_large_eleven_of_refined_half h hS hm4 he4 hb hCore hAbsent hCount hE htPrime htMem

/-- The congruence of the binary valuation gives the inclusive bound 48490. -/
theorem core45_far_m_le_48490_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → padicValNat 2 n ≤ 48490 := by
  intro P T hCount
  have hm := core45_far_m_lt_48494_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  omega

#print axioms far_short_eleven_small_shape_not_dvd
#print axioms core45_far_no_single_large_eleven_of_refined_half
#print axioms core45_far_m_lt_48494_at_eighteen
#print axioms core45_far_m_le_48490_at_eighteen

end OMA.Erdos1052Z11FarHighBinaryClosure
