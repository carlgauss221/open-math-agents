import Erdos1052Z11NearSixLargeShortSeedPacking
import Erdos1052Z11NearBinaryIndexAt1138
import Erdos1052Z11SixLargeEarlySmallBinarySupport
import Erdos1052Z11NearPrefixSeedsThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightSeedPackingAt1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixLargeShortSeedPacking (core45_near_six_large_eighth_and_seed_packing_of_indices)
open OMA.Erdos1052Z11NearBinaryIndexAt1138 (nearBinaryHalvesAt1138 core45_near_binary_half_mem_at_1138)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914 (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private binary_index_prime_odd from Erdos1052Z11NearPrefixSeedsThrough1294
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

private theorem near_index_data_at_1138 {s : ℕ} (hs : s ∈ nearBinaryHalvesAt1138) :
    s ∈ binaryHalvesThrough1294 ∧ s ∈ nearEighteenBinaryHalfIndices ∧
    s ∈ ({2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) ∧ s ≠ 3041 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : nearBinaryHalvesAt1138.all
    (fun k => decide (k ∈ binaryHalvesThrough1294 ∧ k ∈ nearEighteenBinaryHalfIndices ∧
      k ∈ ({2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) ∧ k ≠ 3041)) = true) s hs)

/-- At eleven exponent 1138 the eight-prime small prefix leaves exactly
three small seed divisors and three small exteriors supplied by them. -/
theorem core45_near_eight_seed_packing_at_1138 {n b c : ℕ}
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
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → e = 1138 →
      ∃ U ⊆ S, U.card = 8 ∧ c ∈ U ∧ (∀ p ∈ U, p < 1191 * 10 ^ 27) ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 577 ∧
        K ⊆ S \ U ∧ (S \ U).card = 6 ∧ K.card = 3 ∧
        (∀ x ∈ K, ∃ d ∈ (S \ U) \ K, d ∣ x + 1) ∧
        (∀ d ∈ (S \ U) \ K, ∃ x ∈ K, d ∣ x + 1) := by
  intro P T S G m e X Y K hCount hG he
  let V := S.filter (fun p => p ∣ X)
  let J := S.filter (fun p => p ∣ Y)
  have hs := core45_near_binary_half_mem_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  obtain ⟨hs1294, hsMem, hsEarly, hsNe⟩ := near_index_data_at_1138 hs
  have hsPrime : (m / 2).Prime := (binary_index_prime_odd _ hs1294).1
  have htPrime : (e / 2).Prime := by
    rw [show e / 2 = 569 by omega]
    norm_num
  obtain ⟨U, hUS, hUCard, hcU, hUHi, hUCat, hUNo, hUWeight, hSupply, _, hKUpper, hSat⟩ :=
    core45_near_six_large_eighth_and_seed_packing_of_indices
      h hS hm4 he4 hb hCore hc hcD hCount hG hsMem hsPrime
      (show 191 ≤ e / 2 by omega) (show e / 2 ≤ 62317 by omega) htPrime
  obtain ⟨hB, hE, _, _⟩ := core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore
    hCount hG (show 1138 ≤ e by omega) (show e < 1198 by omega)
  have hVCard : 2 ≤ V.card :=
    (core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore
      hCount hG hB hsEarly).2 hsNe
  have hYComposite : ¬ Y.Prime := (eleven_seed_composite_through_1294 (Or.inl he)).2
  have hJCard : 1 ≤ J.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE hYComposite)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hDisjoint : Disjoint V J := Finset.disjoint_left.mpr fun p hpV hpJ => by
    have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hpDvd := Nat.dvd_gcd (Finset.mem_filter.mp hpV).2 (Finset.mem_filter.mp hpJ).2
    rw [hCoprime.gcd_eq_one] at hpDvd
    exact (hP p (hSP (Finset.mem_filter.mp hpV).1)).1.ne_one (Nat.dvd_one.mp hpDvd)
  have hUnion : K = V ∪ J := by
    ext p
    simp only [K, V, J, Finset.mem_filter, Finset.mem_union]
    tauto
  have hKLo : 3 ≤ K.card := by
    rw [hUnion, Finset.card_union_of_disjoint hDisjoint]
    omega
  have hKCard : K.card = 3 := le_antisymm hKUpper hKLo
  obtain ⟨hRCard, hCoverage⟩ := hSat hKLo
  have hKR : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hUNo p hpU).1 (hUNo p hpU).2⟩
  refine ⟨U, hUS, hUCard, hcU, hUHi, hUCat, hUNo, hUWeight, hKR, hRCard, hKCard, ?_, hCoverage⟩
  intro x hx
  obtain ⟨d, hdR, hdDiv⟩ := hSupply x hx
  refine ⟨d, Finset.mem_sdiff.mpr ⟨hdR, ?_⟩, hdDiv⟩
  intro hdK
  have hdP := hSP (Finset.mem_sdiff.mp hdR).1
  have hxP := hSP (Finset.mem_sdiff.mp (hKR hx)).1
  obtain ⟨hdPrime, hd2⟩ := hP d hdP
  have hd11 := (Finset.mem_filter.mp hdP).2
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  rcases (Finset.mem_filter.mp hdK).2 with hdX | hdY
  · exact hNoBinary d hdPrime hd2 hd11 (hdX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))) x hxP hdDiv
  · have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
    exact hNoEleven d hdPrime hd2 hd11 (hdY.trans (Nat.div_dvd_of_dvd h122)) x hxP hdDiv

#print axioms core45_near_eight_seed_packing_at_1138

end OMA.Erdos1052Z11NearEightSeedPackingAt1138
