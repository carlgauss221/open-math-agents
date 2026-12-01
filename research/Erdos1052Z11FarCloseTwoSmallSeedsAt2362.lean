import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarHeavyTriplesAndPrefix4009At2362
import Erdos1052Z11FarFirstSixFloorsAt264
import Erdos1052Z11FarThreeMinimaAbundance
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarCloseTwoSmallSeedsAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_ordered_nine_small_prefix)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarHeavyTriples4018 (farHeavyNine4018 farHeavyTriples4018)
open OMA.Erdos1052Z11FarHeavyTriplesAndPrefix4009At2362
  (core45_far_two_small_seed_heavy_triples_and_prefix_at_2362)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362
  (core45_single_large_nonseed_binary_halves_at_2362 core45_single_large_nonseed_small_seed_counts_at_2362)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294 (far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ElevenPrefixAt2362 (far_prefix_prime_not_dvd_eleven_at_2362)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11FarFirstSixFloorsAt264 (far_first_six_floors_at_264)
open OMA.Erdos1052Z11FarThreeMinimaAbundance (core45_far_three_minima_abundance_false)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

private theorem heavy_nine_outside_prefix : ∀ p ∈ farHeavyNine4018, p ∉ farNinePrimeList := by
  decide +kernel

/-- The two small seed factors force enough binary weight in the first nine
exteriors to raise the first three minima and contradict abundance. -/
theorem core45_far_two_small_seed_profile_impossible_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card ≠ 2 := by
  intro P T G S m e N X Y K hCount hG hOne hK
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨U, _, hUCard, _, _, hULow, _, hTrip, _, _⟩ :=
    core45_far_two_small_seed_heavy_triples_and_prefix_at_2362
      h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK
  obtain ⟨V, hVS, hVCard, _, hVCatalog, p, q, r, s, t, u, v, w, y, hVEq,
      hPair, hrList, hsList, htList, huList, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
      huHi, hLate, hRest⟩ := core45_far_ordered_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  have hHalves := core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  change m / 2 = 2657 ∨ m / 2 = 2659 at hHalves
  have hHalfTable : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hHalves with hm | hm <;> rw [hm] <;> decide +kernel
  have hmEq : 2 * (m / 2) = m := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNoK (d : ℕ) (hd : d ∈ V) : d ∉ K := by
    intro hdK
    have hCatalog := hVCatalog d hd
    rcases (Finset.mem_filter.mp hdK).2 with hdX | hdY
    · have hNoX := far_prefix_prime_not_dvd_binary_through_1294 hCatalog hHalfTable
        (hP d (hSP (hVS hd))).1
      rw [hmEq] at hNoX
      exact hNoX hdX
    · apply far_prefix_prime_not_dvd_eleven_at_2362 hCatalog
      change d ∣ (1 + 11 ^ n.factorization 11) / 122 at hdY
      rwa [he] at hdY
  let R := S \ (U ∪ K)
  change R ∈ farHeavyTriples4018 392 at hTrip
  have hRNine : R ⊆ farHeavyNine4018 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTrip).1).1
  have hVSub : V ⊆ U := by
    intro d hd
    by_contra hdU
    have hdR : d ∈ R := Finset.mem_sdiff.mpr
      ⟨hVS hd, fun hin => (Finset.mem_union.mp hin).elim hdU (hNoK d hd)⟩
    exact heavy_nine_outside_prefix d (hRNine hdR) (hVCatalog d hd)
  have hVSame : V = U := Finset.eq_of_subset_of_card_le hVSub (by omega)
  have hHigh : 515 ≤ ∑ d ∈ V, padicValNat 2 (d + 1) := hVSame.symm ▸ hULow
  let xs : List ℕ := [p, q, r, s, t, u, v, w, y]
  have hOrdered : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  change V = xs.toFinset at hVEq
  rw [hVEq, List.sum_toFinset _ (hOrdered.imp ne_of_lt)] at hHigh
  simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hHigh
  have hSix : 264 ≤ padicValNat 2 (p + 1) + padicValNat 2 (q + 1) +
      padicValNat 2 (r + 1) + padicValNat 2 (s + 1) + padicValNat 2 (t + 1) +
        padicValNat 2 (u + 1) := by omega
  obtain ⟨hp0, hq0, hr0⟩ :=
    far_first_six_floors_at_264 hb hPair hrList hsList htList huList hpq hqr hrs hst htu huHi hSix
  have hpS : p ∈ S := hVS (by rw [hVEq]; simp [xs])
  have hqS : q ∈ S := hVS (by rw [hVEq]; simp [xs])
  exact core45_far_three_minima_abundance_false h hS hm4 he4 hb hCore hCount hG hpS hqS hpq hp0 hq0 hr0 hRest

/-- Exactly one small exterior divides the binary seed, and every
exterior divisor of the eleven seed exceeds the small-prime cutoff. -/
theorem core45_far_single_small_binary_seed_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      K.card = 1 ∧ (S.filter (fun p => p ∣ X)).card = 1 ∧ ∀ p ∈ S, ¬ p ∣ Y := by
  intro P T G S m e N X Y K hCount hG hOne
  have hNoTwo := core45_far_two_small_seed_profile_impossible_at_2362
    h hS hm4 he4 hb hCore hAbsent he hCount hG hOne
  obtain ⟨_, hYCount, hKBound⟩ :=
    core45_single_large_nonseed_small_seed_counts_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  change (S.filter (fun p => p ∣ Y)).card + 1 ≤ K.card at hYCount
  change K.card ≠ 2 at hNoTwo
  have hKLe : K.card ≤ 2 := hKBound hAbsent
  have hKOne : K.card = 1 := by omega
  have hYEmpty : S.filter (fun p => p ∣ Y) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hNoY (p : ℕ) (hp : p ∈ S) : ¬ p ∣ Y := by
    intro hpY
    have hpIn : p ∈ S.filter (fun q => q ∣ Y) := Finset.mem_filter.mpr ⟨hp, hpY⟩
    rw [hYEmpty] at hpIn
    exact Finset.notMem_empty _ hpIn
  have hXEq : S.filter (fun p => p ∣ X) = K := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpS, hpX⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, Or.inl hpX⟩
    · intro hp
      obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, hpSeed.resolve_right (hNoY p hpS)⟩
  exact ⟨hKOne, hXEq.symm ▸ hKOne, hNoY⟩

#print axioms core45_far_two_small_seed_profile_impossible_at_2362
#print axioms core45_far_single_small_binary_seed_at_2362

end OMA.Erdos1052Z11FarCloseTwoSmallSeedsAt2362
