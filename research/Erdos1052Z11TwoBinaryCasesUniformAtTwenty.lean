import Erdos1052Z11ThreeBinaryCasesAtTwenty
import Erdos1052Z11ElevenExponentAtLeast4282AtTwenty
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11SmallSeedPackingInElevenRange
import Erdos1052Z11ExcludeBinary7522OfSeedCounts

namespace OMA.Erdos1052Z11TwoBinaryCasesUniformAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeBinaryCasesAtTwenty (core45_single_large_nonseed_three_binary_cases_at_twenty)
open OMA.Erdos1052Z11ElevenExponentAtLeast4282AtTwenty (core45_single_large_nonseed_eleven_ge_4282_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SmallSeedPackingInElevenRange (core45_small_seed_packing_in_eleven_range)
open OMA.Erdos1052Z11ExcludeBinary7522OfSeedCounts (core45_binary_exponent_ne_7522_of_small_seed_counts)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The uniform prefix packing and the seed budget leave only two binary
exponents in either 45-prime core. -/
theorem core45_single_large_nonseed_two_binary_cases_at_twenty {n b : ℕ}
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
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (m = 5314 ∨ m = 5318) ∧ W ≤ 863 ∧
        ∃ r, let w := padicValNat 2 (r + 1)
          N = {r} ∧ 4067 ≤ w ∧ w ≤ 4934 ∧ m = W + 384 + w := by
  intro P T S G m e N W hCount hG hOne
  have hCases := core45_single_large_nonseed_three_binary_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have heLo := core45_single_large_nonseed_eleven_ge_4282_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have heHi := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).2.2
  let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, hKCap, hLLo, _, hK, hW, _, _, _, _, _, r, hr, hmEq⟩ :=
    core45_small_seed_packing_in_eleven_range h hS hm4 he4 hb hCore heLo heHi hCases hCount hG hOne
  change L.card + J.card = K.card at hK
  change K.card ≤ 5 at hKCap
  change 4282 ≤ e at heLo
  have hNo := core45_binary_exponent_ne_7522_of_small_seed_counts h hS hm4 he4 hb hCore
    ((by decide : 175 ≤ 4282).trans heLo) hCount hG hOne hLLo (hK.trans_le hKCap)
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hCases
  change m ≠ 7522 at hNo
  have hTwo : m = 5314 ∨ m = 5318 := by omega
  change W ≤ 863 at hW
  change m = W + 384 + padicValNat 2 (r + 1) at hmEq
  exact ⟨hTwo, hW, r, hr, by omega, by omega, hmEq⟩

#print axioms core45_single_large_nonseed_two_binary_cases_at_twenty

end OMA.Erdos1052Z11TwoBinaryCasesUniformAtTwenty
