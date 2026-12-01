import Erdos1052Z11SixLargeElevenCasesBelow2764
import Erdos1052Z11BinaryCasesOfLe5832AtSixLarge
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11NonseedWeightsThrough2558

namespace OMA.Erdos1052Z11SixLargeCasesBelow2764

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCasesBelow2764 (core45_eleven_cases_below_2764_at_six_large)
open OMA.Erdos1052Z11BinaryCasesOfLe5832AtSixLarge (core45_binary_cases_of_le_5832_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_one_or_two_large_nonseed_bounds_through_2558)

/-- The binary residue obstruction leaves two valuations below the small bound. -/
theorem core45_binary_cases_with_mod_eight_of_le_5832 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHi : padicValNat 2 n ≤ 5832) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 := by
  dsimp only
  intro hCount hG
  rcases core45_binary_cases_of_le_5832_at_six_large h hS hm4 he4 hb hCore hmHi hCount hG with
    hSmall | hFirst | hSecond
  · have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
    dsimp only at hMod
    rw [hSmall] at hMod
    norm_num at hMod
  · exact Or.inl hFirst
  · exact Or.inr hSecond

/-- The residue obstruction strengthens the lower bound at six large exteriors. -/
theorem core45_binary_ge_5314_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 5314 ≤ padicValNat 2 n := by
  dsimp only
  intro hCount hG
  by_contra! hmSmall
  rcases core45_binary_cases_with_mod_eight_of_le_5832
    h hS hm4 he4 hb hCore (by omega) hCount hG with hm | hm <;> omega

/-- The four eleven exponents and the binary bounds for one or two large
exterior primes outside both seeds. -/
theorem core45_exponent_cases_below_2764_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 →
      (e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558) ∧ 5314 ≤ m ∧
      1 ≤ N.card ∧ N.card ≤ 3 ∧ (N.card = 1 → m = 5314 ∨ m = 5318) ∧
      (N.card = 2 → m ≤ 10256) := by
  dsimp only
  intro hCount hG
  have he := core45_eleven_cases_below_2764_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hm := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, _, hNonempty, hNHi, _⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hOne, hTwo⟩ := core45_one_or_two_large_nonseed_bounds_through_2558
    h hS hm4 he4 hb hCore he hCount hG
  exact ⟨he, hm, Finset.card_pos.mpr hNonempty, hNHi, fun hN =>
    core45_binary_cases_with_mod_eight_of_le_5832 h hS hm4 he4 hb hCore (hOne hN) hCount hG, hTwo⟩

#print axioms core45_binary_cases_with_mod_eight_of_le_5832
#print axioms core45_binary_ge_5314_at_six_large
#print axioms core45_exponent_cases_below_2764_at_six_large

end OMA.Erdos1052Z11SixLargeCasesBelow2764
