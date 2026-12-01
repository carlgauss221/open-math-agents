import Erdos1052Z11Core45SixLargeFewNonseedsBelow1198
import Erdos1052Z11LargeCombinedBinaryChain
import Erdos1052Z11ShortElevenPairObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeFewNonseedsAtLeast1198

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeFewNonseedsBelow1198 (core45_six_large_few_nonseeds_below_1198)
open OMA.Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound (core45_six_large_eleven_ge_1198_of_heavy_link)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound (core45_six_large_two_nonseed_single_eleven_link_cases)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_six_large_small_binary_weight_bounds core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11LargeCombinedBinaryChain (eleven_seed_successor_chain_impossible_1138_1174)
open OMA.Erdos1052Z11ShortElevenPairObstruction (short_eleven_pair_impossible)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

/-- The two nonseed configurations cannot occur in the short window
between 1138 and 1198. -/
theorem core45_six_large_eleven_ge_1198_of_few_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card ≤ 2 → 1198 ≤ e := by
  intro P T G m e N hCount hG hN
  by_contra! heHi
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, hE, hN2, hNoBinary, hCases, _⟩ :=
    core45_six_large_few_nonseeds_below_1198 h hS hm4 he4 hb hCore hCount hG hN heHi
  have he : e = 1138 ∨ e = 1174 := hCases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨y, hyE, q, hqN, r, hrN, _, hqr, hPair, hqDiv, hShape⟩ :=
    core45_six_large_two_nonseed_single_eleven_link_cases h hS hm4 he4 hb hCore hCount hG hE hN2
  change y ∈ E at hyE
  change q ∈ N at hqN
  change r ∈ N at hrN
  change N = {q, r} at hPair
  have hW := (core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG).1
  change (∑ p ∈ S, w p) ≤ 1528 at hW
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  change N.card = 2 at hN2
  rw [hG, hN2, hPair, Finset.sum_pair hqr] at hVal
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hCombined : 3403 ≤ w q + w r := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hyP := (hP y (hGP (Finset.mem_of_mem_filter _ hyE))).1
  have hqP := (hP q (hGP (Finset.mem_of_mem_filter _ hqN))).1
  have hrP := hP r (hGP (Finset.mem_of_mem_filter _ hrN))
  obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hyE).2
  have hSeed : d * y = Y := by rw [hd, Nat.mul_comm]
  have hqPow : 2 ^ w q ∣ q + 1 := pow_padicValNat_dvd
  have hrPow : 2 ^ w r ∣ r + 1 := pow_padicValNat_dvd
  have hNoHeavy (p : ℕ) (hp : p ∣ y + 1) : w p < 2069 := by
    by_contra! hLarge
    exact heHi.not_ge (core45_six_large_eleven_ge_1198_of_heavy_link h hS hm4 he4 hb hCore hCount hG
      ⟨y, hyE, p, hp, hLarge⟩)
  change ∀ p ∈ B, ∀ q ∈ N, ¬ q ∣ p + 1 at hNoBinary
  rcases hShape with ⟨p, hpB, hrDiv⟩ | hrDiv | hrChain
  · exact hNoBinary p hpB r hrN hrDiv
  · have hqW := hNoHeavy q hqDiv
    have hrW := hNoHeavy r hrDiv
    have hBoth : q * r ∣ y + 1 :=
      ((Nat.coprime_primes hqP hrP.1).mpr hqr).mul_dvd_of_dvd_of_dvd hqDiv hrDiv
    exact short_eleven_pair_impossible he hCombined (by omega : 700 ≤ w q) (by omega : 700 ≤ w r)
      hSeed hBoth hqPow hrPow
  · exact eleven_seed_successor_chain_impossible_1138_1174 he hCombined hyP.pos hSeed hqP.pos
      (hrP.1.odd_of_ne_two hrP.2) hqDiv hrChain hqPow hrPow

#print axioms core45_six_large_eleven_ge_1198_of_few_nonseeds

end OMA.Erdos1052Z11Core45SixLargeFewNonseedsAtLeast1198
