import Erdos1052Z11NineSingleEleven6500Cut
import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
import Erdos1052Z11NineTwoNonseedRelativeBinaryRowsLow
import Erdos1052Z11NineTwoNonseedRelativeBinaryRowsHigh
import Erdos1052Z11NineTwoNonseedRelativeBinaryArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedRelativeBinary

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11NineTwoNonseedElevenCaps (core45_nine_two_nonseeds_eleven_caps)
open OMA.Erdos1052Z11SingleElevenFinalCandidates (core45_nine_single_eleven_half_in_final_window)
open OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndices
open OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
  (mem_remaining_single_eleven_half_indices)
open OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryRows (relative_binary_gap_low relative_binary_gap_high)
open OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryCheck (relativeBinaryGapCheck)
open OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryArithmetic (binary_weight_le_log_of_checked_gap)
open OMA.Erdos1052Z11NineTwoNonseedDirectCofactors (core45_nine_two_nonseed_direct_cofactors)
open OMA.Erdos1052Z11NineTwoNonseedValuationOrders (core45_nine_two_nonseeds_opposite_valuation_orders)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

private theorem far_small_product_bound : (2 : ℕ) ^ 11 * 10 ^ 295 < 2 ^ (990 + 1) := by
  decide +kernel

/-- With two directly supplied nonseeds, the larger binary successor weight is
bounded by the binary logarithm of eleven to half the eleven exponent. -/
theorem core45_nine_two_nonseeds_relative_binary_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let L := ((11 : ℕ) ^ (e / 2)).log2
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      (∃ r s, N = {r, s} ∧ padicValNat 2 (r + 1) < padicValNat 2 (s + 1) ∧
        padicValNat 2 (s + 1) ≤ L + 5) ∧
      m ≤ L + 3163 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ L + 3093) := by
  intro P T G m e Y E N L hCount hNine hOne hTwo
  let t := e / 2
  change e % 4 = 2 at he4
  have heLo : 13094 ≤ e :=
    core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  have heHi : e ≤ 125266 :=
    (core45_nine_two_nonseeds_eleven_caps h hS hm4 he4 hb hCore hCount hNine hOne hTwo).2.1
  have hEven : 2 * t = e := by dsimp only [t]; omega
  have hLo : 6547 ≤ t := by dsimp only [t]; omega
  have hHi : t ≤ 62633 := by dsimp only [t]; omega
  have hCandidate := core45_nine_single_eleven_half_in_final_window h hS hm4 he4 hb hCore
    hCount hNine hOne
  have hIndex := mem_remaining_single_eleven_half_indices hCandidate hLo hHi
  obtain ⟨⟨q, B⟩, hRow, hEq⟩ := List.mem_map.mp hIndex
  change q = t at hEq
  subst q
  have hCheck : relativeBinaryGapCheck t B = true :=
    (List.mem_append.mp hRow).elim relative_binary_gap_low relative_binary_gap_high
  obtain ⟨_, _, r, s, hPair, hOrder, _, hrSmall, _, hsBudget⟩ :=
    core45_nine_two_nonseeds_opposite_valuation_orders h hS hm4 he4 hb hCore hCount hNine hOne hTwo
  change N = {r, s} at hPair
  change m - 3158 ≤ padicValNat 2 (s + 1) at hsBudget
  have hrs : r ≠ s := by
    intro heq
    subst s
    exact lt_irrefl _ hOrder
  obtain ⟨A, _, _, _, _, _, _, _, _, _, hYShape, _, _⟩ :=
    core45_nine_two_nonseed_direct_cofactors h hS hm4 he4 hb hCore hCount hNine hOne hPair hrs
  have hRaw : 244 * A * r * s = (11 : ℕ) ^ e + 123 := raw_eleven_product he4 hYShape
  have hRawSquare : 244 * A * r * s = ((11 : ℕ) ^ t) ^ 2 + 123 := by
    rw [← pow_mul, Nat.mul_comm t 2, hEven]
    exact hRaw
  have hsWeight : padicValNat 2 (s + 1) ≤ L + 5 :=
    binary_weight_le_log_of_checked_gap hCheck hRawSquare
  refine ⟨⟨r, s, hPair, hOrder, hsWeight⟩, by omega, ?_⟩
  intro hAbsent
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, _, hSCard, _, hFar⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  have hFarProd := hFar hAbsent
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250) at hFarProd
  rw [hNine] at hSCard hFarProd
  have hPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hSmall : (∑ p ∈ S, w p) ≤ 990 :=
    small_successor_sum_le (size := 11) (by omega) hPos hFarProd far_small_product_bound
  have hMass := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hMass
  have hrNotS : r ∉ ({s} : Finset ℕ) := fun hMem => hrs (Finset.mem_singleton.mp hMem)
  rw [hNine, hTwo, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hMass
  change w r ≤ 1712 at hrSmall
  change w s ≤ L + 5 at hsWeight
  omega

#print axioms core45_nine_two_nonseeds_relative_binary_bound

end OMA.Erdos1052Z11NineTwoNonseedRelativeBinary
