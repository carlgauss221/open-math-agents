import Erdos1052Z11CountsThrough1726
import Erdos1052Z11BinaryCasesThrough1726
import Erdos1052Z11TwoNonseedBinaryWindow1726
import Erdos1052Z11ThreeNonseedBinaryWindow1726

namespace OMA.Erdos1052Z11BinaryCasesByLargeNonseedCount1726

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11BinaryCasesThrough1726 (core45_binary_half_mem_through_1726_at_six_large)
open OMA.Erdos1052Z11CountsThrough1726 (core45_exterior_counts_through_1726)
open OMA.Erdos1052Z11TwoNonseedBinaryWindow1726
  (core45_binary_half_lt_3733_of_two_large_nonseeds_through_1726)
open OMA.Erdos1052Z11ThreeNonseedBinaryWindow1726
  (core45_binary_half_lt_4463_of_three_large_nonseeds_through_1726)

/-- The binary half-indices below the three-nonseed terminal bound. -/
def threeNonseedBinaryHalvesThrough1726 : List ℕ :=
  [2557, 2657, 2659, 3733, 3761, 3823, 4093, 4153, 4243, 4339]

private theorem two_nonseed_indices {s : ℕ} (hS : s ∈ binaryHalvesThrough1726) (hBound : s < 3733) :
    s = 2557 ∨ s = 2657 ∨ s = 2659 := by
  have hCheck := (by decide +kernel : binaryHalvesThrough1726.all
    (fun s => decide (s < 3733 → s = 2557 ∨ s = 2657 ∨ s = 2659)) = true)
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck s hS)) hBound

private theorem three_nonseed_indices {s : ℕ} (hS : s ∈ binaryHalvesThrough1726) (hBound : s < 4463) :
    s ∈ threeNonseedBinaryHalvesThrough1726 := by
  have hCheck := (by decide +kernel : binaryHalvesThrough1726.all
    (fun s => decide (s < 4463 → s ∈ threeNonseedBinaryHalvesThrough1726)) = true)
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck s hS)) hBound

/-- The binary half-index has three possibilities with two large nonseed
primes and ten possibilities with three. The close profile forces the first count. -/
theorem core45_binary_cases_by_large_nonseed_count_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 →
      ((N.card = 2 ∧ (s = 2557 ∨ s = 2657 ∨ s = 2659)) ∨
        (N.card = 3 ∧ s ∈ threeNonseedBinaryHalvesThrough1726)) ∧
      ((∃ c ∈ closePrimes, c ∣ n) → s = 2557 ∨ s = 2657 ∨ s = 2659) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ n.factorization 11))
  change T.card ≤ 18 → G.card ≤ 6 →
    ((N.card = 2 ∧ (s = 2557 ∨ s = 2657 ∨ s = 2659)) ∨
      (N.card = 3 ∧ s ∈ threeNonseedBinaryHalvesThrough1726)) ∧
    ((∃ c ∈ closePrimes, c ∣ n) → s = 2557 ∨ s = 2657 ∨ s = 2659)
  intro hCount hG
  have hIndex : s ∈ binaryHalvesThrough1726 :=
    core45_binary_half_mem_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  obtain ⟨_, _, _, hNLo, hNHi, _, hClose, _⟩ :=
    core45_exterior_counts_through_1726 h hS hm4 he4 hb hCore heHi hCount hG
  change 2 ≤ N.card at hNLo
  change N.card ≤ 3 at hNHi
  have hTwo (hN : N.card = 2) : s = 2557 ∨ s = 2657 ∨ s = 2659 := by
    exact two_nonseed_indices hIndex
      (core45_binary_half_lt_3733_of_two_large_nonseeds_through_1726
        h hS hm4 he4 hb hCore heHi hCount hG hN)
  refine ⟨?_, fun hNear => hTwo (hClose hNear)⟩
  by_cases hN : N.card = 2
  · exact Or.inl ⟨hN, hTwo hN⟩
  · have hThree : N.card = 3 := by omega
    exact Or.inr ⟨hThree, three_nonseed_indices hIndex
      (core45_binary_half_lt_4463_of_three_large_nonseeds_through_1726
        h hS hm4 he4 hb hCore heHi hCount hG hThree)⟩

#print axioms core45_binary_cases_by_large_nonseed_count_through_1726

end OMA.Erdos1052Z11BinaryCasesByLargeNonseedCount1726
