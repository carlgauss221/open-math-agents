import Erdos1052Z11NearBinaryIndexAt1138
import Erdos1052Z11NearEighteenBinaryPrefixExclusion
import Erdos1052Z11NearSevenLargeElevenPrefixExclusion
import Erdos1052Z11NearLastSmallSeedSuccessor
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightSmallBinarySupplyAt2194

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearBinaryIndexAt1138 (near_eight_small_exterior_catalog_with_close_and_cut)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion (near_eighteen_prefix_prime_not_dvd_binary)
open OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion (near_prefix_prime_not_dvd_eleven)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport (near_last_small_check_of_supported_shape)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor_of_factors)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (not_dvd_either_seed_of_last_small_check)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem binary_half_data {s : ℕ} (hs : s = 2657 ∨ s = 2659) :
    s ∈ nearEighteenBinaryHalfIndices ∧ s.Prime := by
  rcases hs with rfl | rfl <;> exact ⟨by decide +kernel, by norm_num⟩

private theorem eleven_half_data : 191 ≤ 1097 ∧ 1097 ≤ 62317 ∧ Nat.Prime 1097 := by
  exact ⟨by decide +kernel, by decide +kernel, by norm_num⟩

/-- At exponent 2194 the eight catalogued small exteriors avoid both seeds.
Every small binary seed factor has a successor divisor outside those eight exteriors. -/
theorem core45_near_eight_small_binary_supply_at_2194 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 6 → (m / 2 = 2657 ∨ m / 2 = 2659) → e = 2194 →
      ∃ U ⊆ S, U.card = 8 ∧ c ∈ U ∧ (∀ p ∈ U, p < 1191 * 10 ^ 27) ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 569 ∧
        (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) ∧
        (∀ x ∈ S \ U, x ∣ X → ∃ r ∈ S \ U, r ∣ x + 1) := by
  intro P T S G m e X Y hCount hG hs he
  let C := coreWith2179742219647188991 b
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨U, hUS, hCard, hcU, hCut, hCat, hWeight⟩ :=
    near_eight_small_exterior_catalog_with_close_and_cut h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hUT : U ⊆ T := hUS.trans (Finset.filter_subset _ _)
  have hUP : U ⊆ P := hUT.trans Finset.sdiff_subset
  obtain ⟨hsMem, hsPrime⟩ := binary_half_data hs
  have htData : 191 ≤ e / 2 ∧ e / 2 ≤ 62317 ∧ (e / 2).Prime := by
    rw [he]
    exact eleven_half_data
  obtain ⟨htLo, htHi, htPrime⟩ := htData
  have hsOdd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have hmEq : 2 * (m / 2) = m := by omega
  have heEq : 2 * (e / 2) = e := by omega
  have h5 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hXRaw {p : ℕ} (hp : p ∣ X) : p ∣ 2 ^ m + 1 :=
    hp.trans (Nat.div_dvd_of_dvd h5)
  have hYRaw {p : ℕ} (hp : p ∣ Y) : p ∣ 1 + 11 ^ e :=
    hp.trans (Nat.div_dvd_of_dvd h122)
  refine ⟨U, hUS, hCard, hcU, hCut, hCat, hWeight, ?_, ?_⟩
  · intro p hp
    have hpPrime := (hP p (hUP hp)).1
    have hNoX := near_eighteen_prefix_prime_not_dvd_binary (hCat p hp) hsMem hpPrime hsPrime hsOdd
    have hNoY := near_prefix_prime_not_dvd_eleven hpPrime (hCat p hp) htLo htHi (Or.inl htPrime)
    rw [hmEq] at hNoX
    rw [heEq] at hNoY
    exact ⟨fun hpX => hNoX (hXRaw hpX), fun hpY => hNoY (hYRaw hpY)⟩
  · intro x hx hxX
    obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hxS
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    have hxPrime := (hP x hxP).1
    have hFactor : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 ∧ r ∉ C ∪ U := by
      by_contra! hFactors
      have hxTU : x ∈ T \ U := Finset.mem_sdiff.mpr ⟨hxT, hxU⟩
      obtain ⟨j, hj, F, hF, hCard, hEq⟩ := core45_near_last_small_seed_successor_of_factors
        h hS hm4 he4 hb hCore hc hUT hcU hxTU hFactors hxHi (Or.inl (hXRaw hxX))
      have hCheck := near_last_small_check_of_supported_shape hb hc hxPrime hxHi
        (fun d hd => hCat d (Finset.mem_of_mem_erase hd)) hj hF hCard hEq
      have hxFloor : exteriorFloor ≤ x :=
        (floor_and_cases_of_balance hP E hm4 he4 hb hCP x hxP hxC).1
      have hNoX := (not_dvd_either_seed_of_last_small_check hxPrime hxFloor hsOdd
        hsMem htLo htHi (Or.inl htPrime) hCheck).1
      rw [hmEq] at hNoX
      exact hNoX (hXRaw hxX)
    obtain ⟨r, hrPrime, hr2, hr11, hrDvd, hrOut⟩ := hFactor
    have hrP := (facts hP (supported_eleven (e := e)) E).1
      r hrPrime hr2 (by simpa only [Finset.mem_singleton] using hr11) x hxP hrDvd
    have hxOdd := Nat.odd_iff.mp (hxPrime.odd_of_ne_two (hP x hxP).2)
    have hxNext : x + 1 ≤ 10 ^ 45 := by
      have hEven : (10 : ℕ) ^ 45 % 2 = 0 := by decide +kernel
      omega
    have hrS : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hrP, fun hrC => hrOut (Finset.mem_union_left _ hrC)⟩,
        (Nat.le_of_dvd (Nat.succ_pos x) hrDvd).trans hxNext⟩
    exact ⟨r, Finset.mem_sdiff.mpr ⟨hrS, fun hrU => hrOut (Finset.mem_union_right _ hrU)⟩, hrDvd⟩

#print axioms core45_near_eight_small_binary_supply_at_2194

end OMA.Erdos1052Z11NearEightSmallBinarySupplyAt2194
