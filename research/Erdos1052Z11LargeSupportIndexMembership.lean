import Erdos1052Z11LargeSupportIndexCatalogs
import Erdos1052Z11SingletonNonseedIndexBounds
import Erdos1052Z11FiveLargeConditionalElevenCeilings
import Erdos1052Z11FiveLargeStrongerLowerRelation

namespace OMA.Erdos1052Z11LargeSupportIndexMembership

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
open OMA.Erdos1052Z11SingletonNonseedIndexBounds
  (core45_far_singleton_nonseed_index_bounds core45_near_singleton_nonseed_index_bounds)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (core45_far_five_large_half_index_pair_mem core45_near_five_large_half_index_pair_mem)
open OMA.Erdos1052Z11FiveLargeConditionalElevenCeilings
  (core45_far_five_large_conditional_eleven_ceilings core45_near_five_large_conditional_eleven_ceilings)
open OMA.Erdos1052Z11FiveLargeStrongerLowerRelation
  (core45_far_five_large_stronger_lower_relation core45_near_five_large_stronger_lower_relation)
open OMA.Erdos1052Z11RefinedFiveLargeValuationBounds
  (core45_far_five_large_valuation_bounds core45_near_five_large_valuation_bounds)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (core45_five_large_support_distribution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

/-- The actual valuation pair in a far profile belongs to the
catalog with its exact large support counts. -/
theorem core45_far_five_large_support_index_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let st := (m / 2, e / 2)
    T.card ≤ 18 → G.card ≤ 5 →
      (B.card = 2 ∧ V.card = 1 ∧ N.card = 2 ∧ st ∈ farTwoBinaryOneElevenPairs) ∨
      (B.card = 2 ∧ V.card = 2 ∧ N.card = 1 ∧ st ∈ farTwoBinaryTwoElevenPairs) ∨
      (B.card = 3 ∧ V.card = 1 ∧ N.card = 1 ∧ st ∈ farThreeBinaryOneElevenPairs) := by
  dsimp only
  intro hCount hG
  have hPair := core45_far_five_large_half_index_pair_mem
    h hS hm4 he4 hb hCore hAbsent hCount hG
  have hCaps := core45_far_five_large_conditional_eleven_ceilings
    h hS hm4 he4 hb hCore hAbsent hCount hG
  rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with
    ⟨hB, hV, hN⟩ | ⟨hB, hV, hN⟩ | ⟨hB, hV, hN⟩
  · have hE := hCaps.2.1 hV.le
    have hLower := core45_far_five_large_stronger_lower_relation
      h hS hm4 he4 hb hCore hAbsent hCount hG
    refine Or.inl ⟨hB, hV, hN, Finset.mem_filter.mpr ⟨hPair, ?_, hLower⟩⟩
    omega
  · have hE := (core45_far_five_large_valuation_bounds
      h hS hm4 he4 hb hCore hAbsent hCount hG).2
    have hLower := (core45_far_singleton_nonseed_index_bounds
      h hS hm4 he4 hb hCore hAbsent hCount hG hN).2 hV.ge
    refine Or.inr (Or.inl ⟨hB, hV, hN, Finset.mem_filter.mpr ⟨hPair, ?_, hLower⟩⟩)
    omega
  · have hE := hCaps.1 hB.ge
    have hLower := (core45_far_singleton_nonseed_index_bounds
      h hS hm4 he4 hb hCore hAbsent hCount hG hN).1
    refine Or.inr (Or.inr ⟨hB, hV, hN, Finset.mem_filter.mpr ⟨hPair, ?_, hLower⟩⟩)
    omega

/-- The actual valuation pair in a close profile belongs to the
catalog with its exact large support counts. -/
theorem core45_near_five_large_support_index_mem {n b c : ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let st := (m / 2, e / 2)
    T.card ≤ 18 → G.card ≤ 5 →
      (B.card = 2 ∧ V.card = 1 ∧ N.card = 2 ∧ st ∈ nearTwoBinaryOneElevenPairs) ∨
      (B.card = 2 ∧ V.card = 2 ∧ N.card = 1 ∧ st ∈ nearTwoBinaryTwoElevenPairs) ∨
      (B.card = 3 ∧ V.card = 1 ∧ N.card = 1 ∧ st ∈ nearThreeBinaryOneElevenPairs) := by
  dsimp only
  intro hCount hG
  have hPair := core45_near_five_large_half_index_pair_mem
    h hS hm4 he4 hb hCore hc hcD hCount hG
  have hCaps := core45_near_five_large_conditional_eleven_ceilings
    h hS hm4 he4 hb hCore hc hcD hCount hG
  rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with
    ⟨hB, hV, hN⟩ | ⟨hB, hV, hN⟩ | ⟨hB, hV, hN⟩
  · have hE := hCaps.2.1 hV.le
    have hLower := core45_near_five_large_stronger_lower_relation
      h hS hm4 he4 hb hCore hc hcD hCount hG
    refine Or.inl ⟨hB, hV, hN, Finset.mem_filter.mpr ⟨hPair, ?_, hLower⟩⟩
    omega
  · have hE := (core45_near_five_large_valuation_bounds
      h hS hm4 he4 hb hCore hc hcD hCount hG).2
    have hLower := (core45_near_singleton_nonseed_index_bounds
      h hS hm4 he4 hb hCore hc hcD hCount hG hN).2 hV.ge
    refine Or.inr (Or.inl ⟨hB, hV, hN, Finset.mem_filter.mpr ⟨hPair, ?_, hLower⟩⟩)
    omega
  · have hE := hCaps.1 hB.ge
    have hLower := (core45_near_singleton_nonseed_index_bounds
      h hS hm4 he4 hb hCore hc hcD hCount hG hN).1
    refine Or.inr (Or.inr ⟨hB, hV, hN, Finset.mem_filter.mpr ⟨hPair, ?_, hLower⟩⟩)
    omega

#print axioms core45_far_five_large_support_index_mem
#print axioms core45_near_five_large_support_index_mem

end OMA.Erdos1052Z11LargeSupportIndexMembership
