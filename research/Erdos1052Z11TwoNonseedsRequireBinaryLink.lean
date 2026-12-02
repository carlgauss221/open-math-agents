import Erdos1052Z11SmallBinarySupportAtThreeExponents
import Erdos1052Z11ThreeLargeBinarySuccessorObstruction
import Erdos1052Z11ThreeSophieExponents
import Erdos1052Z11TwoNonseedBinaryCasesWithoutBinaryLink
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11TwoNonseedBinaryCasesWithoutBinaryLink
  (core45_three_binary_one_eleven_without_binary_link_at_twenty
   core45_two_large_nonseed_binary_cases_without_binary_link_at_twenty)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- With six large exteriors and two large nonseeds, some large binary
prime supplies a large nonseed through its successor. -/
theorem core45_two_large_nonseeds_have_binary_link_at_twenty {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 2 → ∃ p ∈ B, ∃ r ∈ N, r ∣ p + 1 := by
  intro P T G m e B N hCount hG hN
  by_contra! hNo
  have hB : B.card = 3 := (core45_three_binary_one_eleven_without_binary_link_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN hNo).1
  have hm := (core45_two_large_nonseed_binary_cases_without_binary_link_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN hNo).2
  have hL := core45_small_binary_support_le_five_at_twenty h hS hm4 he4 hb hCore hm hCount hG
  have hSCap := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) E
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNoLarge (p : ℕ) (hp : p ∈ B) (q : ℕ) (hq : q ∈ G) (hDiv : q ∣ p + 1) : False := by
    have hpP := hGP (Finset.mem_filter.mp hp).1
    have hqP := hGP hq
    obtain ⟨hqPrime, hq2⟩ := hP q hqP
    have hq11 := (Finset.mem_filter.mp hqP).2
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hq,
      fun hX => hNoBinary q hqPrime hq2 hq11 hX p hpP hDiv,
      fun hY => hNoEleven q hqPrime hq2 hq11 hY p hpP hDiv⟩
    exact hNo p hp q hqN hDiv
  exact core45_three_large_binary_successors_require_large_divisor h hS hm4 he4 hb hCore hm
    (normalized_blocks_at_three_exponents hm) hB hL hSCap hNoLarge

#print axioms core45_two_large_nonseeds_have_binary_link_at_twenty

end OMA.Erdos1052Z11SophieSourceBudget
