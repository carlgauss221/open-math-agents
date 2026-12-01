import Erdos1052Z11Core45SophieCofactorLinkCutoff
import Erdos1052Z11Core45ShortElevenCompleteLinks
import Erdos1052Z11NearSixLargeShortElevenBinaryRefinement
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45NearShortElevenLinkPairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45ShortElevenCompleteLinks (core45_six_large_short_eleven_complete_links)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases (shortElevenBinaryPairsNear)
open OMA.Erdos1052Z11Core45SophieCofactorLinkCutoff (core45_short_eleven_binary_link_weight_le)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearSixLargeShortElevenBinaryRefinement (core45_near_six_large_short_eleven_binary_cases)
open OMA.Erdos1052Z11Core45ShortElevenCofactor (core45_short_eleven_seed_cofactor)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11LowElevenSuccessorWeight
  (shortElevenSmallFactorSuccessorWeightCutoff short_eleven_successor_weight_impossible_of_small_factor)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

/-- The exponent pairs left by the binary and eleven successor cutoffs. -/
def nearShortElevenLinkPairs : List (ℕ × ℕ) :=
  [(838,2657),(838,2659),(838,3041),(842,2657),(842,2659),(842,3041),
   (898,2657),(898,2659),(898,2897),(898,2971),(898,3041),
   (914,2657),(914,2659),(914,2897),(914,2971),(914,3041)]

private theorem checked_link_pairs :
    shortElevenBinaryPairsNear.filter (fun row =>
      decide (row.2 = 3041 ∨ row.2 ≤ 1431 + shortElevenSmallFactorSuccessorWeightCutoff row.1)) =
      nearShortElevenLinkPairs := by
  decide +kernel

/-- The composite-block successor cutoffs leave sixteen near exponent pairs. -/
theorem core45_near_short_eleven_link_pairs {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e < 1138 → (e, m / 2) ∈ nearShortElevenLinkPairs := by
  intro P T G m e hCount hG heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  let s := m / 2
  let k := m / 4
  let C := shortElevenSmallFactorSuccessorWeightCutoff e
  obtain ⟨hW, hGrid⟩ := core45_near_six_large_short_eleven_binary_cases h hS hm4 he4 hb hCore hc hcD
    hCount hG heHi
  change W ≤ 1081 + (if s = 3041 then 149 else 0) at hW
  change (e, s) ∈ nearShortElevenLinkPairs
  rw [← checked_link_pairs]
  apply List.mem_filter.mpr
  refine ⟨hGrid, decide_eq_true ?_⟩
  change s = 3041 ∨ s ≤ 1431 + C
  by_cases hs : s = 3041
  · exact Or.inl hs
  right
  rw [if_neg hs, add_zero] at hW
  change m % 4 = 2 at hm4
  have hsRel : m = 2 * s ∧ s = 2 * k + 1 := by dsimp only [s, k]; omega
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  obtain ⟨_, hE, hN, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  change N.card = 3 at hN
  obtain ⟨y, hy, r, hr, p, hp, q, hq, a, ha, z, hz, _, hTriple, _, hrDvd, hpDvd, hqDvd, _⟩ :=
    core45_six_large_short_eleven_complete_links h hS hm4 he4 hb hCore hCount hG heHi
  change N = {r, p, q} at hTriple
  have hpq : p ≠ q := by
    rintro rfl
    have hSing : ({p, p} : Finset ℕ) = {p} := by ext x; simp
    rw [hTriple, hSing] at hN
    have hPair := Finset.card_insert_le r ({p} : Finset ℕ)
    rw [Finset.card_singleton] at hPair
    omega
  have hrFresh : r ∉ ({p, q} : Finset ℕ) := by
    intro hrMem
    rw [hTriple, Finset.insert_eq_of_mem hrMem, Finset.card_pair hpq] at hN
    omega
  have hLink := core45_short_eleven_binary_link_weight_le h hS hm4 he4 hb hCore hCount hG heHi hs
  have hpW : w p ≤ k - 15 := hLink a ha p (Finset.mem_of_mem_filter _ hp) hpDvd
  have hqW : w q ≤ k - 15 := hLink z hz q (Finset.mem_of_mem_filter _ hq) hqDvd
  obtain ⟨d, hd, hdEq, _⟩ := core45_short_eleven_seed_cofactor h hS hm4 he4 hb hCore hE heCases y hy
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hy
  have hyP : y ∈ P := Finset.sdiff_subset (Finset.mem_of_mem_filter _ hyG)
  have hrW : w r < C := by
    by_contra! hLarge
    exact short_eleven_successor_weight_impossible_of_small_factor heCases hd
      (hP y hyP).1.pos hdEq hrDvd ((pow_dvd_pow 2 hLarge).trans pow_padicValNat_dvd)
  have hSplit := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = W + (∑ x ∈ N, w x) + 382 at hSplit
  rw [hTriple, Finset.sum_insert hrFresh, Finset.sum_pair hpq] at hSplit
  omega

#print axioms core45_near_short_eleven_link_pairs

end OMA.Erdos1052Z11Core45NearShortElevenLinkPairs
