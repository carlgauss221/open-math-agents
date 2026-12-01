import Erdos1052Z11FarOneSeedFourSmallWeightsAt2362
import Erdos1052Z11FourSmallExteriorWeightCases

namespace OMA.Erdos1052Z11FarOneSeedTerminalCasesAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FarOneSeedFourSmallWeightsAt2362 (core45_far_one_seed_four_small_weights_at_2362)
open OMA.Erdos1052Z11FourSmallExteriorWeightCases (core45_four_small_exterior_weight_cases)

set_option maxRecDepth 16000

/-- Splitting the four remaining small exteriors by successor weight
gives a lower bound on the terminal weight for each count. -/
theorem core45_far_one_seed_terminal_weight_cases_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    let w := fun p : ℕ => padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r ∈ N, N = {r} ∧ 3888 ≤ w r ∧ w r ≤ 4035 ∧ (m / 2 = 2659 → 3892 ≤ w r) ∧
        ∃ U ⊆ S, U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 509 ∧
          (∀ p ∈ U, p ∈ farNinePrimeList) ∧ Disjoint U K ∧
          let R := S \ (U ∪ K)
          let H := R.filter (fun p => 90 ≤ w p)
          R.card = 4 ∧ H.Nonempty ∧
            (H.card = 1 → 4012 ≤ w r ∧ (∀ p ∈ H, 118 ≤ w p) ∧ (∀ p ∈ R, 66 ≤ w p) ∧
              (m / 2 = 2659 → 4016 ≤ w r ∧ (∀ p ∈ H, 122 ≤ w p) ∧ ∀ p ∈ R, 70 ≤ w p)) ∧
            (H.card = 2 → 3967 ≤ w r ∧ (m / 2 = 2659 → 3971 ≤ w r)) ∧
            (H.card = 3 → 3926 ≤ w r ∧ (m / 2 = 2659 → 3930 ≤ w r)) := by
  intro P T G S m e N X Y K w hCount hG hOne
  obtain ⟨r, hrN, hrSingle, hrLo, hrHi, hrHigh, U, hUS, hUCard, hUW, hCatalog, hDisjoint,
      hRCard, hRLo, hRHigh, _, hSum⟩ :=
    core45_far_one_seed_four_small_weights_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne
  change (∑ p ∈ U, w p) ≤ 509 at hUW
  let R := S \ (U ∪ K)
  let H := R.filter (fun p => 90 ≤ w p)
  have hRS : R ⊆ S := Finset.sdiff_subset
  change R.card = 4 at hRCard
  change 385 ≤ ∑ p ∈ R, w p at hRLo
  change (m / 2 = 2659 → 389 ≤ ∑ p ∈ R, w p) at hRHigh
  change m = (∑ p ∈ R, w p) + (∑ p ∈ U, w p) + 385 + w r at hSum
  obtain ⟨hH, _, hByOne, hByTwo, hByThree⟩ :=
    core45_four_small_exterior_weight_cases h hS hm4 he4 hb hCore hRS hRCard hRLo
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  refine ⟨r, hrN, hrSingle, hrLo, hrHi, hrHigh, U, hUS, hUCard, hUW, hCatalog, hDisjoint,
    hRCard, hH, ?_, ?_, ?_⟩
  · intro hCard
    obtain ⟨hCap, hTopLo, hAllLo, hHigher⟩ := hByOne hCard
    change (∑ p ∈ R, w p) ≤ 408 at hCap
    exact ⟨by omega, hTopLo, hAllLo, fun hm => ⟨by omega, hHigher (hRHigh hm)⟩⟩
  · intro hCard
    have hCap := hByTwo hCard
    change (∑ p ∈ R, w p) ≤ 453 at hCap
    exact ⟨by omega, fun hm => by omega⟩
  · intro hCard
    have hCap := hByThree hCard
    change (∑ p ∈ R, w p) ≤ 494 at hCap
    exact ⟨by omega, fun hm => by omega⟩

#print axioms core45_far_one_seed_terminal_weight_cases_at_2362

end OMA.Erdos1052Z11FarOneSeedTerminalCasesAt2362
