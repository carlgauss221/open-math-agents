import Erdos1052Z11Core45SixLargeShortElevenBinaryCases
import Erdos1052Z11Core45SixLargeThirdNonseedBinarySupplier
import Erdos1052Z11LargeCombinedBinaryChain
import Erdos1052Z11ShortElevenPairObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ShortElevenIsolatedLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases
  (shortElevenBinaryPairs shortElevenBinaryPairsFar core45_six_large_short_eleven_binary_cases)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45ShortElevenCofactor (core45_short_eleven_seed_cofactor)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound (elevenTerminalExponent)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget (core45_six_large_joint_seed_prefix_weight_budget)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_at_838_842_898_914)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_weight_of_isolated_eleven_link)
open OMA.Erdos1052Z11LowElevenSuccessorWeight
  (shortElevenSmallFactorSuccessorWeightCutoff short_eleven_successor_weight_impossible_of_small_factor)
open OMA.Erdos1052Z11Core45SixLargeThirdNonseedBinarySupplier (core45_six_large_third_nonseed_binary_supplier)
open OMA.Erdos1052Z11LargeCombinedBinaryChain (short_eleven_seed_successor_chain_impossible)
open OMA.Erdos1052Z11ShortElevenPairObstruction (four_eleven_pair_impossible)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 5000

/-- In the short eleven window the eleven factor supplies only one large
nonseed, even after allowing a further successor link. The distant
profiles retain only the two least binary half-indices. -/
theorem core45_six_large_short_eleven_isolated_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1 ∧
        (∀ q ∈ N, q ≠ r → ¬ (q ∣ y + 1 ∨ q ∣ r + 1)) ∧
        3 * (m / 4) ≤ (∑ q ∈ N.erase r, padicValNat 2 (q + 1)) + 1913) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m / 2 = 2657 ∨ m / 2 = 2659) := by
  intro P T G m e E N hCount hG heHi
  let s := m / 2
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L := elevenTerminalExponent e - 63
  let C := shortElevenSmallFactorSuccessorWeightCutoff e
  let U := S.filter (fun p => p ∣ Y)
  let V := S.filter (fun p => p ∣ X)
  obtain ⟨hB, hE, hN, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  change e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914 at heCases
  obtain ⟨hPairs, hFarPairs⟩ :=
    core45_six_large_short_eleven_binary_cases h hS hm4 he4 hb hCore hCount hG heHi
  change (e, s) ∈ shortElevenBinaryPairs at hPairs
  have hsCases : s ∈ ({2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) := by
    simp [shortElevenBinaryPairs] at hPairs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨hV, hVMore⟩ := core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore hCount hG hB hsCases
  change 1 ≤ V.card at hV
  change s ≠ 3041 → 2 ≤ V.card at hVMore
  have hUCard : 0 < U.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_at_838_842_898_914 h hS hm4 he4 hb hCore hE heCases)
  have htPrime : (e / 2).Prime :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  obtain ⟨hAll, hFar⟩ := core45_six_large_joint_seed_prefix_weight_budget h hS hm4 he4 hb hCore
    hCount hG htPrime (by omega)
  change W + 149 * (U.card + V.card) ≤ 1602 at hAll
  change (∀ c ∈ closePrimes, ¬ c ∣ n) → W + 149 * (U.card + V.card) ≤ 1370 at hFar
  obtain ⟨⟨y, hyE, r, hrN, hrDvd⟩, _⟩ :=
    core45_six_large_three_nonseed_requires_eleven_link h hS hm4 he4 hb hCore hCount hG hB hE hN
  change y ∈ E at hyE
  change r ∈ N at hrN
  obtain ⟨d, hd, hdY, hyL⟩ := core45_short_eleven_seed_cofactor h hS hm4 he4 hb hCore hE heCases y hyE
  change d * y = Y at hdY
  change y + 1 ≤ 2 ^ L at hyL
  have hCL : C ≤ 1576 ∧ L ≤ 3095 := by
    dsimp only [C, L]
    rcases heCases with he | he | he | he <;> rw [he] <;> decide
  have hyCap : y + 1 ≤ 2 ^ 3095 := hyL.trans (Nat.pow_le_pow_right (by decide) hCL.2)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 := hP p (hGP (Finset.mem_of_mem_filter _ hp))
  have hyPos : 1 ≤ y := (hP y (hGP (Finset.mem_of_mem_filter _ hyE))).1.pos
  have hCut (p : ℕ) (hp : p ∣ y + 1) : w p < C := by
    by_contra! hLarge
    exact short_eleven_successor_weight_impossible_of_small_factor heCases hd hyPos hdY hp
      ((pow_dvd_pow 2 hLarge).trans pow_padicValNat_dvd)
  have hVal := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = W + (∑ p ∈ N, w p) + 382 at hVal
  have hmLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hsEven : m = 2 * s := by
    change m % 4 = 2 at hm4
    dsimp only [s]
    omega
  have hOnly (q : ℕ) (hqN : q ∈ N) (hqr : q ≠ r) (hPath : q ∣ y + 1 ∨ q ∣ r + 1) : False := by
    obtain ⟨a, _, p, _, har, haq, hNTriple, _, _, haW⟩ :=
      core45_six_large_third_nonseed_binary_supplier h hS hm4 he4 hb hCore hCount hG hE hN
        y hyE hyCap r hrN hrDvd q hqN hqr hPath
    change N = {r, q, a} at hNTriple
    change w a ≤ m / 4 + 5 at haW
    have hrFresh : r ∉ ({q, a} : Finset ℕ) := by simp [hqr.symm, har.symm]
    rw [hNTriple, Finset.sum_insert hrFresh, Finset.sum_pair haq.symm] at hVal
    have hCombined : 2444 ≤ w r + w q := by
      by_cases hs : s = 3041
      · omega
      · have hMore := hVMore hs
        omega
    have hrPow : (2 : ℕ) ^ w r ∣ r + 1 := pow_padicValNat_dvd
    have hqPow : (2 : ℕ) ^ w q ∣ q + 1 := pow_padicValNat_dvd
    rcases hPath with hDirect | hChain
    · have hrW := hCut r hrDvd
      have hqW := hCut q hDirect
      have hPairDvd : r * q ∣ y + 1 :=
        ((Nat.coprime_primes (hPrime r hrN).1 (hPrime q hqN).1).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hrDvd hDirect
      exact four_eleven_pair_impossible heCases hCombined (by omega : 800 ≤ w r) (by omega : 800 ≤ w q)
        hdY hPairDvd hrPow hqPow
    · exact short_eleven_seed_successor_chain_impossible heCases hCombined hyPos hdY
        (hPrime r hrN).1.pos ((hPrime q hqN).1.odd_of_ne_two (hPrime q hqN).2) hrDvd hChain hrPow hqPow
  rw [← Finset.sum_erase_add N w hrN] at hVal
  have hrW := hCut r hrDvd
  have hCombined : 3 * (m / 4) ≤ (∑ q ∈ N.erase r, w q) + 1913 := by
    by_cases hs : s = 3041
    · omega
    · have hMore := hVMore hs
      omega
  refine ⟨⟨y, hyE, r, hrN, hrDvd, hOnly, hCombined⟩, ?_⟩
  intro hAbsent
  have hFarWeight := hFar hAbsent
  have hPairWeight := core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore
    hE hN y hyE r hrN hOnly
  change (∑ p ∈ N.erase r, w p) ≤ s + 10 at hPairWeight
  have hsNe : s ≠ 3041 := by omega
  have hMore := hVMore hsNe
  have hsHi : s < 2897 := by omega
  have hPairFar := hFarPairs hAbsent
  change (e, s) ∈ shortElevenBinaryPairsFar at hPairFar
  simp [shortElevenBinaryPairsFar] at hPairFar
  omega

#print axioms core45_six_large_short_eleven_isolated_link

end OMA.Erdos1052Z11Core45ShortElevenIsolatedLink
