import Erdos1052Z11FarThreeNonseedElevenCap
import Erdos1052Z11FarThreePrefixElevenPower
import Erdos1052Z11ElevenHalfIndicesThrough20358
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeNonseedElevenCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedElevenCap (core45_far_eleven_le_18878_of_three_large_nonseeds)
open OMA.Erdos1052Z11FarThreePrefixElevenPower (core45_far_three_nonseed_eleven_power_and_floor)
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
  (elevenHalvesThrough20358 eleven_halves_through_20358_eq)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390 mem_elevenSurvivors61390)
open private core45_eleven_half_index_mem_of_lt_38890 from Erdos1052Z11FiveLargeHalfIndexCases

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

/-- The eleven half-indices left in the far profile with three large nonseeds. -/
def farThreeNonseedElevenHalves : List ℕ :=
  elevenHalvesThrough20358.filter (fun t => decide (4129 ≤ t ∧ t ≤ 9439))

theorem far_three_nonseed_eleven_halves_length : farThreeNonseedElevenHalves.length = 236 := by
  decide +kernel

private theorem far_three_nonseed_eleven_half_upper {t : ℕ}
    (ht : t ∈ farThreeNonseedElevenHalves) : t ≤ 9431 := by
  have hCheck : farThreeNonseedElevenHalves.all (fun t => decide (t ≤ 9431)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck _ ht)

/-- The surviving eleven half-index is on the 236-entry catalog. -/
theorem core45_far_eleven_catalog_of_three_large_nonseeds {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 →
      e / 2 ∈ farThreeNonseedElevenHalves ∧ e ≤ 18862 := by
  intro P T G m e B E N hCount hm hB hE hN
  change e % 4 = 2 at he4
  obtain ⟨_, heHi, htPrime⟩ :=
    core45_far_eleven_le_18878_of_three_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN
  obtain ⟨_, _, heLo⟩ :=
    core45_far_three_nonseed_eleven_power_and_floor h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN
  change e ≤ 18878 at heHi
  change 8258 ≤ e at heLo
  have htShort : e / 2 ∈ elevenSurvivors19445 :=
    core45_eleven_half_index_mem_of_lt_38890 h hS hm4 he4 hb hCore
      (show 838 ≤ e by omega) (show e < 38890 by omega) htPrime
  have htLong : e / 2 ∈ elevenSurvivors61390 :=
    mem_elevenSurvivors61390.mpr (Or.inr (Or.inr (Or.inl htShort)))
  have htOld : e / 2 ∈ elevenHalvesThrough20358 := by
    apply List.mem_toFinset.mp
    rw [eleven_halves_through_20358_eq]
    exact Finset.mem_filter.mpr ⟨htLong, by omega, by omega⟩
  have ht : e / 2 ∈ farThreeNonseedElevenHalves :=
    List.mem_filter.mpr ⟨htOld, decide_eq_true ⟨by omega, by omega⟩⟩
  have htHi := far_three_nonseed_eleven_half_upper ht
  exact ⟨ht, by omega⟩

#print axioms far_three_nonseed_eleven_halves_length
#print axioms core45_far_eleven_catalog_of_three_large_nonseeds

end OMA.Erdos1052Z11FarThreeNonseedElevenCatalog
