import Erdos1052Z11RefinedTerminalFromPacking
import Erdos1052Z11SmallSeedPackingAtRemainingWindow

namespace OMA.Erdos1052Z11RemainingWindowFromRows

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11DividedLatticeData2974 (terminalWeightFloor2974)
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyElevenSeed)
open OMA.Erdos1052Z11RefinedTerminalCofactorAtTwenty (RefinedTerminalRowsCover)
open OMA.Erdos1052Z11RefinedTerminalFromPacking (core45_refined_terminal_contradiction_of_packing)
open OMA.Erdos1052Z11TwoBinaryCasesBelow3566 (core45_two_binary_cases_of_eleven_between_3202_3566)
open OMA.Erdos1052Z11SmallSeedPackingAtRemainingWindow (core45_small_seed_packing_at_remaining_window)
open OMA.Erdos1052Z11RemainingWindowSeedPrefixChecks (remaining_eleven_exponent_data)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- A certified row cover excludes the corresponding remaining exponent below 3566. -/
theorem core45_remaining_eleven_window_contradiction {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ))
    (hRows : RefinedTerminalRowsCover (n.factorization 11)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → False := by
  intro P T G m e N hCount hG hOne
  have heRange : 3202 ≤ n.factorization 11 ∧ n.factorization 11 < 3566 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  have hmCases := (core45_two_binary_cases_of_eleven_between_3202_3566
    h hS hm4 he4 hb hCore heRange.1 heRange.2 hCount hG hOne).1
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let k := K.card
  obtain ⟨_, hkHi, hLLo, _, hLJK, _, _, hW2, hW3, hW4, hW5,
    r, hrN, hwLo, hwHi, hmEq, _, _, _, _, _⟩ :=
    core45_small_seed_packing_at_remaining_window h hS hm4 he4 hb hCore
      he hmCases hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change k ≤ 5 at hkHi
  change L.card + J.card = k at hLJK
  change 1 ≤ L.card at hLLo
  change (2 ≤ k → W ≤ 734) at hW2
  change (3 ≤ k → W ≤ 609) at hW3
  change (4 ≤ k → W ≤ 480) at hW4
  change (5 ≤ k → W ≤ 332) at hW5
  change 4067 ≤ w at hwLo
  change m = W + 384 + w at hmEq
  change m = 5314 ∨ m = 5318 at hmCases
  have hkLo : 1 ≤ k := by omega
  have hwFloor : terminalWeightFloor2974 k ≤ w := by
    interval_cases k <;> simp only [terminalWeightFloor2974] <;> omega
  have hWLo : 4930 - w ≤ W := by omega
  have hSeedEq : 122 * earlyElevenSeed e = 1 + 11 ^ e :=
    Nat.mul_div_cancel' (remaining_eleven_exponent_data he).1
  have hOdd : ¬ 2 ∣ earlyElevenSeed e := by
    change e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he <;> rw [he] <;> decide +kernel
  exact core45_refined_terminal_contradiction_of_packing h hS hm4 he4 hb hCore
    hmCases (by omega) hOdd hSeedEq hRows hCount hG hOne hkHi hLLo hLJK hrN hwFloor hwHi hWLo

#print axioms core45_remaining_eleven_window_contradiction

end OMA.Erdos1052Z11RemainingWindowFromRows
