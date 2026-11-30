import Erdos1052Z11RefinedHalfIndexCatalogs
import Erdos1052Z11FiveLargeHalfIndexRelations
import Erdos1052Z11FiveLargeHalfIndexCases
import Erdos1052Z11RefinedFiveLargeValuationBounds
import Erdos1052Z11SixLargeShortEleven

namespace OMA.Erdos1052Z11FiveLargeHalfIndexPairs

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
  (farBinaryHalfIndices7571 farElevenHalfIndices15112 nearBinaryHalfIndices7851 nearElevenHalfIndices15669)
open OMA.Erdos1052Z11FiveLargeHalfIndexRelations
  (core45_far_five_large_half_index_relations core45_near_five_large_half_index_relations)
open OMA.Erdos1052Z11FiveLargeHalfIndexCases
  (core45_five_large_high_half_indices_mem core45_near_five_large_high_half_indices_mem)
open OMA.Erdos1052Z11RefinedFiveLargeValuationBounds
  (core45_far_five_large_valuation_bounds core45_near_five_large_valuation_bounds)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

/-- The remaining index pairs satisfy the supplier bound and the normalized
eleven support bound specialized to the far product. -/
def farFiveLargeHalfIndexPairs : Finset (ℕ × ℕ) :=
  (farBinaryHalfIndices7571 ×ˢ farElevenHalfIndices15112).filter fun st =>
    15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧
    104139 * st.2 < 180618 * st.1 + 206599997

/-- The close profile uses its own catalogs and small exterior product. -/
def nearFiveLargeHalfIndexPairs : Finset (ℕ × ℕ) :=
  (nearBinaryHalfIndices7851 ×ˢ nearElevenHalfIndices15669).filter fun st =>
    15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧
    104139 * st.2 < 180618 * st.1 + 213949997

theorem core45_far_five_large_half_index_pair_mem {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (padicValNat 2 n / 2, n.factorization 11 / 2) ∈ farFiveLargeHalfIndexPairs := by
  dsimp only
  intro hCount hG
  have heLarge := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  have hEarlier := core45_five_large_high_half_indices_mem h hS hm4 he4 hb hCore heLarge hCount hG
  have hBounds := core45_far_five_large_valuation_bounds h hS hm4 he4 hb hCore hAbsent hCount hG
  have hsLt : padicValNat 2 n / 2 < 7571 :=
    (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr hBounds.1
  have htLt : n.factorization 11 / 2 < 15112 :=
    (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr (hBounds.2.trans_le (by decide : 30223 ≤ 15112 * 2))
  rw [farFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨?_, ?_⟩, core45_far_five_large_half_index_relations h hS hm4 he4 hb hCore hAbsent hCount hG⟩
  · rw [farBinaryHalfIndices7571, Finset.mem_filter]
    exact ⟨hEarlier.1, hsLt⟩
  · rw [farElevenHalfIndices15112, Finset.mem_filter]
    exact ⟨hEarlier.2, htLt⟩

theorem core45_near_five_large_half_index_pair_mem {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (padicValNat 2 n / 2, n.factorization 11 / 2) ∈ nearFiveLargeHalfIndexPairs := by
  dsimp only
  intro hCount hG
  have heLarge := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  have hEarlier := core45_near_five_large_high_half_indices_mem h hS hm4 he4 hb hCore
    hc hcD heLarge hCount hG
  have hBounds := core45_near_five_large_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG
  have hsLt : padicValNat 2 n / 2 < 7851 :=
    (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr hBounds.1
  have htLt : n.factorization 11 / 2 < 15669 :=
    (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr (hBounds.2.trans_le (by decide : 31337 ≤ 15669 * 2))
  rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨?_, ?_⟩, core45_near_five_large_half_index_relations h hS hm4 he4 hb hCore hc hcD hCount hG⟩
  · rw [nearBinaryHalfIndices7851, Finset.mem_filter]
    exact ⟨hEarlier.1, hsLt⟩
  · rw [nearElevenHalfIndices15669, Finset.mem_filter]
    exact ⟨hEarlier.2, htLt⟩

#print axioms core45_far_five_large_half_index_pair_mem
#print axioms core45_near_five_large_half_index_pair_mem

end OMA.Erdos1052Z11FiveLargeHalfIndexPairs
