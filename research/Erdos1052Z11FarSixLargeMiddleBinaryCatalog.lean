import Erdos1052Z11FarSixLargeEarlySmallSeedWeight
import Erdos1052Z11Core45ElevenSupplierAt1214And1294
import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11Core45LowElevenLinkedBinaryCases
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11BinaryHalf3041Obstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixLargeMiddleBinaryCatalog

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294 (core45_far_six_large_twenty_eleven_cases_below1574)
open OMA.Erdos1052Z11FarSixLargeEarlySmallSeedWeight (core45_far_six_large_early_seed_counts_and_small_weight)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_far_six_large_small_binary_weight_le_1278)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11Core45ElevenSupplierAt1214And1294
  (middleElevenSupplierSizeExponent core45_eleven_cofactor_at_1214_or_1294
    core45_middle_eleven_successor_weight_lt)
open OMA.Erdos1052Z11ElevenSupplierArithmetic1214And1294
  (middleElevenDirectWeightCutoff middleElevenPairWeightCutoff middleElevenChainWeightCutoff
    middle_eleven_pair_impossible middle_eleven_chain_impossible)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_three_nonseed_remaining_supplier_cases)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_weight_of_isolated_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

/-- The isolated and clustered eleven successor cases obey the same
bound on the binary half-index in terms of the small binary weight. -/
theorem core45_six_large_middle_binary_half_cap_of_seed_counts {n b M : ℕ}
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
    let Y := (1 + 11 ^ e) / 122
    let BSeed := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → (e = 1214 ∨ e = 1294) →
      BSeed.card = 2 → E.card = 1 → N.card = 3 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ M →
      m / 2 ≤ M + 391 + middleElevenDirectWeightCutoff e := by
  intro P T S G m e Y BSeed E N hCount hG he hB hE hN hW
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let D := middleElevenDirectWeightCutoff e
  let C := middleElevenChainWeightCutoff e
  let B := middleElevenSupplierSizeExponent e
  change m % 4 = 2 at hm4
  change (∑ p ∈ S, w p) ≤ M at hW
  change m / 2 ≤ M + 391 + D
  have hVal : m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 :=
    core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  obtain ⟨y, hyE, r, hrN, hrDvd⟩ := (core45_six_large_three_nonseed_requires_eleven_link
    h hS hm4 he4 hb hCore hCount hG hB hE hN).1
  change y ∈ E at hyE
  change r ∈ N at hrN
  by_cases hPair : ∃ q ∈ N, q ≠ r ∧ (q ∣ y + 1 ∨ q ∣ r + 1)
  · obtain ⟨q, hqN, hqr, hLink⟩ := hPair
    obtain ⟨d, hd, hdY, hyCap⟩ :=
      core45_eleven_cofactor_at_1214_or_1294 h hS hm4 he4 hb hCore he hE y hyE
    rcases core45_three_nonseed_remaining_supplier_cases h hS hm4 he4 hb hCore
      hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink with hSmall |
      ⟨z, _, _, _, hzr, hzq, hTriple, _, _, hzW, _⟩
    · change (∑ p ∈ N, w p) ≤ B + 3 at hSmall
      have hSize : B + 385 ≤ 2 * (391 + D) := by
        rcases he with hEq | hEq <;> simp [B, D, hEq, middleElevenSupplierSizeExponent,
          middleElevenDirectWeightCutoff]
      omega
    · obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
      have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hNP (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 := hP p (hGP (Finset.mem_of_mem_filter _ hp))
      have hyPos := (hP y (hGP (Finset.mem_of_mem_filter _ hyE))).1.pos
      have hPairW : w r + w q < C := by
        by_contra! hHeavy
        rcases hLink with hDirect | hChain
        · have hPairCut : middleElevenPairWeightCutoff e ≤ C := by
            rcases he with hEq | hEq <;> simp [C, hEq, middleElevenPairWeightCutoff,
              middleElevenChainWeightCutoff]
          have hBoth := Nat.Prime.dvd_mul_of_dvd_ne hqr.symm (hNP r hrN).1 (hNP q hqN).1 hrDvd hDirect
          exact middle_eleven_pair_impossible he (hPairCut.trans hHeavy) hd hyPos hdY hBoth
            pow_padicValNat_dvd pow_padicValNat_dvd
        · exact middle_eleven_chain_impossible he hHeavy hyPos (Finset.mem_filter.mp hyE).2
            (hNP r hrN).1.pos ((hNP q hqN).1.odd_of_ne_two (hNP q hqN).2) hrDvd hChain
            pow_padicValNat_dvd pow_padicValNat_dvd
      change N = {r, q, z} at hTriple
      have hrFresh : r ∉ ({q, z} : Finset ℕ) := by simp [hqr.symm, hzr.symm]
      rw [hTriple, Finset.sum_insert hrFresh, Finset.sum_pair hzq.symm] at hVal
      change w z ≤ m / 4 + 5 at hzW
      have hSize : 2 * (386 + C) ≤ 3 * (391 + D) := by
        rcases he with hEq | hEq <;> simp [C, D, hEq, middleElevenChainWeightCutoff,
          middleElevenDirectWeightCutoff]
      omega
  · have hOnly (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) : ¬ (q ∣ y + 1 ∨ q ∣ r + 1) :=
      fun hLink => hPair ⟨q, hq, hqr, hLink⟩
    have hOther : (∑ p ∈ N.erase r, w p) ≤ m / 2 + 10 :=
      core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore hE hN y hyE r hrN hOnly
    have hrW : w r < D :=
      core45_middle_eleven_successor_weight_lt h hS hm4 he4 hb hCore he hE y hyE hrDvd
    rw [← Finset.sum_erase_add N w hrN] at hVal
    omega

theorem core45_far_six_large_middle_binary_half_cap {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e < 1574 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ M →
      m / 2 ≤ M + 391 + middleElevenDirectWeightCutoff e := by
  intro P T S G m e hCount hG heHi hW
  obtain ⟨he, hB, hE, hN⟩ := core45_far_six_large_twenty_eleven_cases_below1574
    h hS hm4 he4 hb hCore hAbsent hCount hG heHi
  exact core45_six_large_middle_binary_half_cap_of_seed_counts h hS hm4 he4 hb hCore
    hCount hG he hB hE hN hW

/-- Eight binary half-indices remain for each of the two eleven exponents. -/
def farMiddleBinaryHalves : List ℕ := [2657,2659,2897,2971,3011,3083,3217,3251]

def farMiddleElevenPairs : List (ℕ × ℕ) :=
  [1214,1294].flatMap (fun e => farMiddleBinaryHalves.map (fun s => (e,s)))

private def initialMiddleBinaryHalves : List ℕ := farMiddleBinaryHalves ++ [3761]

private theorem checked_initial_filter :
    nearEighteenBinaryHalfIndices.filter (fun s => decide (2657 ≤ s ∧ s ≤ 3899 ∧ s ≠ 3041)) =
      initialMiddleBinaryHalves := by decide +kernel

private theorem checked_seed_catalog :
    initialMiddleBinaryHalves.all (fun s => decide (s ∈ binaryHalvesThrough1294)) = true := by
  decide +kernel

private theorem checked_pairs :
    ([1214,1294].flatMap (fun e => initialMiddleBinaryHalves.filterMap (fun s =>
      if 2657 ≤ s ∧ s ≤ 903 + 391 + middleElevenDirectWeightCutoff e then some (e,s) else none))) =
      farMiddleElevenPairs := by decide +kernel

/-- The distant window below 1574 has a certified binary half-index catalog. -/
theorem core45_far_six_large_middle_binary_pairs {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 6 → e < 1574 → (e, s) ∈ farMiddleElevenPairs := by
  intro P T G e s hCount hG heHi
  let m := padicValNat 2 n
  change m % 4 = 2 at hm4
  have hsEq : s = m / 2 := rfl
  have he := (core45_far_six_large_twenty_eleven_cases_below1574
    h hS hm4 he4 hb hCore hAbsent hCount hG heHi).1
  change e = 1214 ∨ e = 1294 at he
  have hW := core45_far_six_large_small_binary_weight_le_1278 h hS hm4 he4 hb hCore hAbsent hCount hG
  have hsCap : s ≤ 1278 + 391 + middleElevenDirectWeightCutoff e :=
    core45_far_six_large_middle_binary_half_cap (M := 1278) h hS hm4 he4 hb hCore hAbsent
      hCount hG heHi hW
  have hsHi : s ≤ 3899 := by
    rcases he with hEq | hEq <;>
      simp [hEq, middleElevenDirectWeightCutoff] at hsCap <;> omega
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hsNe : s ≠ 3041 := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hsCatalog := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (by
    change m ≤ 109630
    omega)).1
  have hsInitial : s ∈ nearEighteenBinaryHalfIndices.filter
      (fun s => decide (2657 ≤ s ∧ s ≤ 3899 ∧ s ≠ 3041)) :=
    List.mem_filter.mpr ⟨hsCatalog, decide_eq_true ⟨hsLo, hsHi, hsNe⟩⟩
  rw [checked_initial_filter] at hsInitial
  have hsTable : s ∈ binaryHalvesThrough1294 :=
    of_decide_eq_true (List.all_eq_true.mp checked_seed_catalog s hsInitial)
  have hW' := (core45_far_six_large_early_seed_counts_and_small_weight
    h hS hm4 he4 hb hCore hAbsent hCount hG heHi hsTable).2.2
  have hsCap' : s ≤ 903 + 391 + middleElevenDirectWeightCutoff e :=
    core45_far_six_large_middle_binary_half_cap (M := 903) h hS hm4 he4 hb hCore hAbsent
      hCount hG heHi hW'
  rw [← checked_pairs]
  have heMem : e ∈ ([1214,1294] : List ℕ) := by simp [he]
  refine List.mem_flatMap.mpr ⟨e, heMem, List.mem_filterMap.mpr ⟨s, hsInitial, ?_⟩⟩
  simp [hsLo, hsCap']

#print axioms core45_six_large_middle_binary_half_cap_of_seed_counts
#print axioms core45_far_six_large_middle_binary_half_cap
#print axioms core45_far_six_large_middle_binary_pairs

end OMA.Erdos1052Z11FarSixLargeMiddleBinaryCatalog
