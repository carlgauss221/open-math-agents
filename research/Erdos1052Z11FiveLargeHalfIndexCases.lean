import Erdos1052Z11FiveLargeElevenHalfIndexSieve
import Erdos1052Z11ElevenHalf521Obstruction
import Erdos1052Z11FiveLargeElevenRefinement
import Erdos1052Z11FiveLargeBinaryHalfIndexCases
import Erdos1052Z11Core45NoSmallSeedDivisor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeHalfIndexCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenValuationBound (core45_eleven_half_prime_of_five_large)
open OMA.Erdos1052Z11FiveLargeElevenRefinement
  (core45_eleven_lt_38890_of_five_large core45_near_eleven_lt_32182_of_five_large)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751 nearBinarySurvivors8063)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases
  (core45_five_large_binary_half_index_mem core45_near_five_large_binary_half_index_mem)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445 nearElevenSurvivors16091)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenExcludedByDivisor five_large_eleven_divisor_of_mem)
open OMA.Erdos1052Z11ElevenHalf521Obstruction (core45_eleven_half_ne_521)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open private upper_divisor_witness from Erdos1052Z11NearSixteenElevenHalfIndexSieve

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

private theorem core45_eleven_half_index_mem_of_lt_38890 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 838 ≤ n.factorization 11) (heHi : n.factorization 11 < 38890)
    (htPrime : (n.factorization 11 / 2).Prime) :
    n.factorization 11 / 2 ∈ elevenSurvivors19445 := by
  let e := n.factorization 11
  let t := e / 2
  change t ∈ elevenSurvivors19445
  have htLo : 419 ≤ t := by dsimp only [t, e]; omega
  have htHi : t < 19445 := by dsimp only [t, e]; omega
  have htOld : t < 20538 := htHi.trans (by decide)
  have heEq : 2 * t = e := by dsimp only [t, e]; omega
  have hNoWitness (hd : ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122) : False := by
    obtain ⟨d, hdOne, hdHi, hdDiv⟩ := hd
    rw [heEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hdOne
      (hdHi.trans_le (by decide))).2 hdDiv
  have htEarlier : t ∈ nearSixteenElevenSurvivors := by
    apply Finset.mem_union.mpr
    by_cases htSmall : t < 1382
    · exact Or.inl ((far_sixteen_eleven_half_index_survivors htPrime htLo htSmall).resolve_right hNoWitness)
    · exact Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt htSmall, htOld⟩, htPrime⟩,
          fun htExcluded => hNoWitness (upper_divisor_witness htOld htExcluded)⟩)
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨htEarlier, htHi⟩, ?_⟩
  intro htExcluded
  rcases Finset.mem_insert.mp htExcluded with ht521 | htDivisor
  · exact core45_eleven_half_ne_521 h hS hm4 he4 hb hCore ht521
  · exact hNoWitness (five_large_eleven_divisor_of_mem htOld htDivisor)

/-- The two half-indices lie in the verified finite sets in the high branch. -/
theorem core45_five_large_high_half_indices_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ binarySurvivors9751 ∧ n.factorization 11 / 2 ∈ elevenSurvivors19445 := by
  dsimp only
  intro hCount hGCount
  exact ⟨core45_five_large_binary_half_index_mem h hS hm4 he4 hb hCore heLarge hCount hGCount,
    core45_eleven_half_index_mem_of_lt_38890 h hS hm4 he4 hb hCore heLarge
      (core45_eleven_lt_38890_of_five_large h hS hm4 he4 hb hCore heLarge hCount hGCount)
      (core45_eleven_half_prime_of_five_large h hS hm4 he4 hb hCore hCount hGCount)⟩

/-- The close-profile bounds further restrict each half-index. -/
theorem core45_near_five_large_high_half_indices_mem {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ nearBinarySurvivors8063 ∧ n.factorization 11 / 2 ∈ nearElevenSurvivors16091 := by
  dsimp only
  intro hCount hGCount
  have hNear := core45_near_eleven_lt_32182_of_five_large h hS hm4 he4 hb hCore hc hcD heLarge hCount hGCount
  refine ⟨core45_near_five_large_binary_half_index_mem h hS hm4 he4 hb hCore
    hc hcD heLarge hCount hGCount, ?_⟩
  have hEleven := (core45_five_large_high_half_indices_mem h hS hm4 he4 hb hCore
    heLarge hCount hGCount).2
  obtain ⟨hEarlier, hNew⟩ := Finset.mem_sdiff.mp hEleven
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hEarlier).1, by omega⟩, hNew⟩

#print axioms core45_five_large_high_half_indices_mem
#print axioms core45_near_five_large_high_half_indices_mem

end OMA.Erdos1052Z11FiveLargeHalfIndexCases
