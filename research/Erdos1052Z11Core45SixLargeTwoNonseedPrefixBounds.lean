import Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
import Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
import Erdos1052Z11NearSixLargeSevenSmallWeight
import Erdos1052Z11FarSixteenElevenHalfIndexSieve
import Erdos1052Z11SmallSeedDivisorsAt503And2591
import Erdos1052Z11ElevenHalf521Obstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
  (core45_six_large_two_nonseed_weight_le_of_single_eleven
    eleven_normalized_successor_le_pow elevenTerminalExponent)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (core45_far_nine_small_exteriors_catalog)
open OMA.Erdos1052Z11SixLargePrefixWeightCaps (far_six_large_prefix_binary_weight_le)
open OMA.Erdos1052Z11NearSixLargeSevenSmallWeight (core45_near_six_large_seven_small_weight_at_twenty)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_eleven_half_ne_503)
open OMA.Erdos1052Z11ElevenHalf521Obstruction (core45_eleven_half_ne_521)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private weight_le_of_disjoint_prefix from Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem remaining_eleven_half_indices_below_569 :
    (elevenSurvivors.filter (fun t => 493 ≤ t ∧ t < 569)) = ({503, 521} : Finset ℕ) := by
  decide +kernel

/-- Bounds on the total binary successor weight of the small exteriors. -/
theorem core45_six_large_small_binary_weight_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1528 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1370) := by
  intro P T S G hCount hG
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hSCard : S.card ≤ 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hSmall (p : ℕ) (hp : p ∈ S) : w p ≤ 150 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have hPrefix {A : Finset ℕ} {C : ℕ} (hAS : A ⊆ S) (hWeight : (∑ p ∈ A, w p) ≤ C) :
      (∑ p ∈ S, w p) ≤ C + 150 * (14 - A.card) := by
    have hBound := weight_le_of_disjoint_prefix (U := ∅) hAS (by simp) (by simp)
      hSCard hWeight (by simp) hSmall
    simpa only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] using hBound
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : (∑ p ∈ S, w p) ≤ 1370 := by
    obtain ⟨A, hAS, hACard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
    have hBound := hPrefix hAS (far_six_large_prefix_binary_weight_le hACard.le hCat)
    rw [hACard] at hBound
    exact hBound
  have hSWeight : (∑ p ∈ S, w p) ≤ 1528 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      obtain ⟨A, hAS, hACard, _, hWeight⟩ :=
        core45_near_six_large_seven_small_weight_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
      have hBound := hPrefix hAS hWeight
      rw [hACard] at hBound
      exact hBound
    · exact (hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩)).trans (by decide)
  exact ⟨hSWeight, hFar⟩

/-- Each large seed divisor contributes exactly one to the binary weight.
Separate these contributions from the small exteriors and large nonseeds. -/
theorem core45_exterior_binary_weight_split {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 := by
  intro P T S G m e N w
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpOut⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
    by_cases hpBin : p ∣ 2 ^ m + 1
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBin
    have hpEleven : p ∣ 1 + 11 ^ e := by
      by_contra hpNoEleven
      exact hpOut (Finset.mem_filter.mpr ⟨hpG, hpBin, hpNoEleven⟩)
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by simpa only [Nat.add_comm] using hpEleven)
  have hGSum : (∑ p ∈ G, w p) = (G.card - N.card) + ∑ p ∈ N, w p := by
    have hRest : (∑ p ∈ G \ N, w p) = (G \ N).card := calc
      _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
      _ = _ := by simp
    rw [← Finset.sum_sdiff hNG, hRest, Finset.card_sdiff_of_subset hNG]
  have hSumSplit : (∑ p ∈ S, w p) + ∑ p ∈ G, w p = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have hVal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP hBalance hm4 he4 hb hCP
  rw [← hSumSplit, hGSum] at hVal
  omega

/-- The prefix weights tighten the relative exponent bounds for two large
nonseeds and one large eleven factor. Without a binary supplier, the
first possible eleven half-index lies at or above 569. -/
theorem core45_six_large_two_nonseed_eleven_prefix_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let L := elevenTerminalExponent e
    let NoBinary := ∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 2 →
      m ≤ m / 4 + 1916 + L ∧
      (NoBinary → 1138 ≤ e ∧ m ≤ 1913 + L) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        m ≤ m / 4 + 1758 + L ∧ (NoBinary → m ≤ 1755 + L)) := by
  intro P T G m e B E N L NoBinary hCount hG hE hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hSWeight, hFar⟩ := core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG
  change (∑ p ∈ S, w p) ≤ 1528 at hSWeight
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  obtain ⟨hWeight, hNoWeight⟩ := core45_six_large_two_nonseed_weight_le_of_single_eleven
    h hS hm4 he4 hb hCore hCount hG hE hN
    (eleven_normalized_successor_le_pow (e := e) (by omega) (by omega))
  change (∑ p ∈ N, w p) ≤ m / 4 + 5 + L at hWeight
  change NoBinary → (∑ p ∈ N, w p) ≤ L + 2 at hNoWeight
  refine ⟨by omega, ?_, ?_⟩
  · intro hNo
    have hTight := hNoWeight hNo
    have hmCap : m ≤ 1913 + L := by omega
    have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    have heLower : 986 ≤ e := by
      by_contra! he
      have hTerm : L ≤ 3394 := by dsimp [L, elevenTerminalExponent]; omega
      omega
    refine ⟨?_, hmCap⟩
    by_contra! he
    have htPrime := (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
    change (e / 2).Prime at htPrime
    have htLo : 493 ≤ e / 2 := by omega
    have htHi : e / 2 < 569 := by omega
    rcases far_sixteen_eleven_half_index_survivors htPrime (by omega) (by omega) with hKeep | hSmall
    · have htMem : e / 2 ∈ elevenSurvivors.filter (fun t => 493 ≤ t ∧ t < 569) :=
        Finset.mem_filter.mpr ⟨hKeep, htLo, htHi⟩
      rw [remaining_eleven_half_indices_below_569] at htMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at htMem
      exact htMem.elim (core45_eleven_half_ne_503 h hS hm4 he4 hb hCore)
        (core45_eleven_half_ne_521 h hS hm4 he4 hb hCore)
    · obtain ⟨d, hd, hdHi, hdDvd⟩ := hSmall
      rw [show 2 * (e / 2) = e by omega] at hdDvd
      exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans_le (by decide))).2 hdDvd
  · intro hAbsent
    have hFarWeight := hFar hAbsent
    change (∑ p ∈ S, w p) ≤ 1370 at hFarWeight
    exact ⟨by omega, fun hNo => by have := hNoWeight hNo; omega⟩

#print axioms core45_six_large_small_binary_weight_bounds
#print axioms core45_exterior_binary_weight_split
#print axioms core45_six_large_two_nonseed_eleven_prefix_bounds

end OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
