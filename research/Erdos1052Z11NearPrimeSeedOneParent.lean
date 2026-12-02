import Erdos1052Z11NearTwoParentPrimeSeedsRows
import Erdos1052Z11NearParentCatalogPrimeSeeds
import Erdos1052Z11NearLastSmallPrimeSeedParent
import Erdos1052Z11NearTwoParentCompositeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrimeSeedOneParent

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (nearLastSmallAvailableFactors)
open OMA.Erdos1052Z11NearLastSmallParentProducts (near_last_parent_mem)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck prime_seed_not_dvd_of_checked_candidate)
open OMA.Erdos1052Z11NearTwoParentCompositeElevenRows (mem_near_two_parent_composite_eleven_parents)
open OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData
  (nearTwoParentPrimeSeedCandidates near_two_parent_prime_seed_check_of_row)
open OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows (near_two_parent_prime_seed_rows_checked)
open OMA.Erdos1052Z11NearParentCatalogPrimeSeeds (near_parent_catalog_prime_seeds_checked)
open OMA.Erdos1052Z11NearTwoParentCompositeEleven (near_last_small_one_parent_shape_of_obstructions)
open OMA.Erdos1052Z11NearLastSmallPrimeSeedParent
  (core45_near_prime_seed_not_dvd_of_checks core45_near_last_small_seed_requires_parent_at_twenty)
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem prime_seeds_checked_of_two_parent_shape {x p q j : ℕ}
    (hRows : ∀ j : ℕ, (j = 0 ∨ j = 2 ∨ j = 4) →
      (nearTwoParentPrimeSeedCandidates j).all nearPrimeSeedsCheck = true)
    (hx : x ≤ 10 ^ 45 - 36)
    (hWheel : Nat.gcd x coreOnlySmallDivisors.prod = 1)
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hq : q ∈ closePrimes ∨ q ∈ nearNinePrimeList)
    (hpLo : 25364273089539473407 ≤ p) (hqLo : 25364273089539473407 ≤ q)
    (hNe : p ≠ q) (hj : j = 0 ∨ j = 2 ∨ j = 4)
    (hEq : x + 1 = 2 * 11 ^ j * p * q) : nearPrimeSeedsCheck x = true := by
  have hFit : 2 * 11 ^ j * p * q ≤ 10 ^ 45 - 35 := hEq ▸ (by omega : x + 1 ≤ 10 ^ 45 - 35)
  have hTwo : 2 ≤ (2 : ℕ) * 11 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have hProduct : 2 * p * q ≤ 10 ^ 45 - 35 :=
    (Nat.mul_le_mul_right q (Nat.mul_le_mul_right p hTwo)).trans hFit
  have hpHi : p < 2 * 10 ^ 25 := by
    by_contra! hpBig
    have hLo := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpBig) hqLo
    exact (by decide +kernel : ¬ 2 * (2 * 10 ^ 25) * 25364273089539473407 ≤ (10 : ℕ) ^ 45 - 35)
      (hLo.trans hProduct)
  have hqHi : q < 2 * 10 ^ 25 := by
    by_contra! hqBig
    have hLo := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpLo) hqBig
    exact (by decide +kernel : ¬ 2 * 25364273089539473407 * (2 * 10 ^ 25) ≤ (10 : ℕ) ^ 45 - 35)
      (hLo.trans hProduct)
  have hpMem := mem_near_two_parent_composite_eleven_parents hp hpHi
  have hqMem := mem_near_two_parent_composite_eleven_parents hq hqHi
  have hX : 2 * 11 ^ j * p * q - 1 = x := by omega
  rcases lt_or_gt_of_ne hNe with hOrder | hOrder
  · simpa only [hX] using near_two_parent_prime_seed_check_of_row (hRows j hj)
      hpMem hqMem hOrder hFit (hX.symm ▸ hWheel)
  · have hSwap : 2 * 11 ^ j * q * p = 2 * 11 ^ j * p * q := by ac_rfl
    have hxSwap : 2 * 11 ^ j * q * p - 1 = x := by rw [hSwap,hX]
    simpa only [hxSwap] using near_two_parent_prime_seed_check_of_row (hRows j hj)
      hqMem hpMem hOrder (hSwap.symm ▸ hFit) (hxSwap.symm ▸ hWheel)

/-- The prefix avoids both seeds. A seed divisor in the final small position
uses exactly one previous exterior in its successor. -/
theorem core45_near_last_small_prime_seed_one_parent_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 →
      ∃ U ⊆ S, U.card = 10 ∧ c ∈ U ∧
        (∀ d ∈ U, d ∈ closePrimes ∨ d ∈ nearNinePrimeList) ∧
        (∀ q ∈ U, ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e) ∧
        ∃ x ∈ T \ U, S \ U = {x} ∧ x.Prime ∧ x ≤ 10 ^ 45 - 36 ∧
          ((x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) →
            ∃ j : ℕ, j ≤ 42 ∧ j % 2 = 0 ∧
              ∃ p ∈ U.erase c, 25364273089539473407 ≤ p ∧
                ∃ D ⊆ availableFactors b c, D.card ≤ 2 ∧
                  x + 1 = 2 * 11 ^ j * p * ∏ d ∈ D, d) := by
  intro P C T S G m e hCount hNine
  obtain ⟨U,hUS,hUCard,hcU,hCatalog,x,hxOut,hOnly,hxPrime,hCut,
    a,j,F,hF,hFew,hPair,hShape,hParent⟩ :=
    core45_near_last_small_seed_requires_parent_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor (q : ℕ) (hq : q ∈ T) : 25364273089539473407 ≤ q :=
    (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP q
      (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2).1
  have hAvoid (q : ℕ) (hqU : q ∈ U) : ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e := by
    have hqT : q ∈ T := Finset.mem_of_mem_filter _ (hUS hqU)
    have hqPrime := (hP q (Finset.mem_sdiff.mp hqT).1).1
    have hqLo := hFloor q hqT
    have hChecked := near_parent_catalog_prime_seeds_checked q (near_last_parent_mem (hCatalog q hqU)) (coprime_core_only_wheel hqPrime hqLo)
    have hNoBoth := core45_near_prime_seed_not_dvd_of_checks (x := q) h hS hm4 he4 hb hCore hc hcD
      hCount hNine (fun _ _ ha ht htLo htHi =>
        prime_seed_not_dvd_of_checked_candidate hqPrime (by omega) ht htLo htHi ha hChecked)
    exact ⟨fun hBin => hNoBoth (Or.inl hBin), fun hEleven => hNoBoth (Or.inr hEleven)⟩
  refine ⟨U,hUS,hUCard,hcU,hCatalog,hAvoid,x,hxOut,hOnly,hxPrime,hCut,?_⟩
  intro hSeed
  obtain ⟨ha,hOne⟩ := hParent hSeed
  have hUFloor (q : ℕ) (hq : q ∈ U.erase c) : 25364273089539473407 ≤ q :=
    hFloor q (Finset.mem_of_mem_filter _ (hUS (Finset.mem_of_mem_erase hq)))
  have hxLo := hFloor x (Finset.mem_sdiff.mp hxOut).1
  apply near_last_small_one_parent_shape_of_obstructions hb hc hCut hUFloor
    hF hFew hPair hShape ha hOne
  intro p q hp hq hNe hj hxShape
  have hChecked := prime_seeds_checked_of_two_parent_shape near_two_parent_prime_seed_rows_checked hCut
    (coprime_core_only_wheel hxPrime hxLo)
    (hCatalog p (Finset.mem_of_mem_erase hp)) (hCatalog q (Finset.mem_of_mem_erase hq))
    (hUFloor p hp) (hUFloor q hq) hNe hj hxShape
  exact (core45_near_prime_seed_not_dvd_of_checks h hS hm4 he4 hb hCore hc hcD
    hCount hNine (fun _ _ ha ht htLo htHi =>
      prime_seed_not_dvd_of_checked_candidate hxPrime (by omega) ht htLo htHi ha hChecked)) hSeed

#print axioms core45_near_last_small_prime_seed_one_parent_at_twenty

end OMA.Erdos1052Z11NearPrimeSeedOneParent
