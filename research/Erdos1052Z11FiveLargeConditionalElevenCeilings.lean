import Erdos1052Z11FiveLargeElevenRefinement
import Erdos1052Z11FoldedBinaryTailCard
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11RefinedFiveLargeValuationBounds
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11FarSmallExteriorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeConditionalElevenCeilings

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenRefinement (core45_binary_folded_eleven_support_data)
open OMA.Erdos1052Z11FoldedBinaryTailCard (folded_binary_prefix_tail_card)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (core45_five_large_support_distribution)
open OMA.Erdos1052Z11RefinedFiveLargeValuationBounds
  (core45_far_five_large_valuation_bounds core45_near_five_large_valuation_bounds)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11FixedFactorTailIteration (no_abundance_balance_with_fixed_factor)
open OMA.Erdos1052Z11TwoElevenDivisorsTailGap (no_balance_with_one_eleven_divisor)
open private W weight_one from Erdos1052Z11Without240283
open private binary_folded_prefix_data from Erdos1052Z11FiveLargeElevenValuationBound

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 32000

private theorem conditional_eleven_ceilings_of_product {n b M a binaryLimit elevenLimit : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : 0 < M) (ha : 2 ≤ a)
    (hDenBound : 2 ^ padicValNat 2 n * (10 ^ 194 * M) ≤ 10 ^ (a - 2))
    (hBinaryFloor : 10 ^ (4 * a) ≤ (11 : ℕ) ^ binaryLimit)
    (hElevenFloor : 122 * M * 10 ^ (4 * a) ≤ (11 : ℕ) ^ elevenLimit) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ M →
      (3 ≤ B.card → e < binaryLimit) ∧ (V.card ≤ 1 → e < elevenLimit) ∧
        (elevenLimit ≤ e → B.card = 2 ∧ V.card = 2 ∧ N.card = 1) := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let E := (11 : ℕ) ^ e
  let B := G.filter (fun p => p ∣ X)
  let V := G.filter (fun p => p ∣ (1 + E) / 122)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let Q := T.filter (fun p => p ∣ X)
  let D := (C ∪ (S \ Q)) ∪ Q
  change T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S, p) ≤ M →
    (3 ≤ B.card → e < binaryLimit) ∧ (V.card ≤ 1 → e < elevenLimit) ∧
      (elevenLimit ≤ e → B.card = 2 ∧ V.card = 2 ∧ N.card = 1)
  intro hCount hG hSmall
  have heLarge : 838 ≤ e := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  have hQPos : 0 < W (2 ^ m) := zero_lt_one.trans_le (weight_one _)
  have hBinary : 3 ≤ B.card → e < binaryLimit := by
    intro hThree
    by_contra! he
    have hQT : Q ⊆ T := Finset.filter_subset _ _
    have hBX : Q.filter (fun p => 10 ^ 45 < p) = B := by
      ext p
      simp only [Q, B, G, Finset.mem_filter, and_assoc]
      tauto
    have hTailEq : (P \ D).card + B.card = G.card := by
      rw [← hBX]
      exact folded_binary_prefix_tail_card (L := 10 ^ 45) hQT
    have hTail : (P \ D).card ≤ 2 := by omega
    obtain ⟨hXProd, hXCard⟩ := core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount
    obtain ⟨hpPos, hDP, _, hDen, hBalance⟩ :=
      binary_folded_prefix_data h hS hm4 hb hCore hQT hXProd hXCard hG hSmall
    have hE : 10 ^ (a * 2 ^ 2) ≤ E := by
      rw [show a * 2 ^ 2 = 4 * a by omega]
      exact hBinaryFloor.trans (Nat.pow_le_pow_right (by decide) he)
    exact no_abundance_balance_with_fixed_factor hQPos hpPos hDP hTail
      (by decide) ha (hDen.trans hDenBound) hE hBalance
  have hEleven : V.card ≤ 1 → e < elevenLimit := by
    intro hVCard
    by_contra! he
    obtain ⟨D₀, hpPos, hDP, hTail, hV, _, hSupport, hDen, hBalance⟩ :=
      core45_binary_folded_eleven_support_data h hS hm4 he4 hb hCore heLarge hCount hG hSmall
    have hE : 122 * M * 10 ^ (4 * a) ≤ E :=
      hElevenFloor.trans (Nat.pow_le_pow_right (by decide) he)
    exact no_balance_with_one_eleven_divisor hQPos hpPos hDP hTail hV hVCard
      (Nat.mul_pos (by decide) hM) hSupport ha (hDen.trans hDenBound) hE hBalance
  refine ⟨hBinary, hEleven, fun he => ?_⟩
  rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with
    hTwo | hMiddle | hThree
  · exact (hEleven hTwo.2.1.le).not_ge he |>.elim
  · exact hMiddle
  · exact (hEleven hThree.2.1.le).not_ge he |>.elim

/-- In the far profiles, three large binary divisors or at most one large
eleven divisor impose the respective stricter ceilings on the exponent of 11. -/
theorem core45_far_five_large_conditional_eleven_ceilings {n b : ℕ}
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
    T.card ≤ 18 → G.card ≤ 5 →
      (3 ≤ B.card → e < 19878) ∧ (V.card ≤ 1 → e < 20284) ∧
        (20284 ≤ e → B.card = 2 ∧ V.card = 2 ∧ N.card = 1) := by
  dsimp only
  intro hCount hG
  have hm := (core45_far_five_large_valuation_bounds
    h hS hm4 he4 hb hCore hAbsent hCount hG).1
  obtain ⟨_, _, _, _, hSmall⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 421) ≤ 10 ^ (5175 - 2) := calc
    _ ≤ 2 ^ 15141 * (10 ^ 194 * 10 ^ 421) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    _ ≤ _ := by decide +kernel
  exact conditional_eleven_ceilings_of_product (M := 10 ^ 421) (a := 5175)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide) hDen
    (by decide +kernel) (by decide +kernel) hCount hG hSmall

/-- The same support restrictions for a profile containing a close exterior prime. -/
theorem core45_near_five_large_conditional_eleven_ceilings {n b c : ℕ}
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
    T.card ≤ 18 → G.card ≤ 5 →
      (3 ≤ B.card → e < 20608) ∧ (V.card ≤ 1 → e < 21034) ∧
        (21034 ≤ e → B.card = 2 ∧ V.card = 2 ∧ N.card = 1) := by
  dsimp only
  intro hCount hG
  have hm := (core45_near_five_large_valuation_bounds
    h hS hm4 he4 hb hCore hc hcD hCount hG).1
  have hSmall := core45_near_small_exterior_product_le_442
    h hS hm4 he4 hb hCore hc hcD hCount
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 442) ≤ 10 ^ (5365 - 2) := calc
    _ ≤ 2 ^ 15701 * (10 ^ 194 * 10 ^ 442) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    _ ≤ _ := by decide +kernel
  exact conditional_eleven_ceilings_of_product (M := 10 ^ 442) (a := 5365)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide) hDen
    (by decide +kernel) (by decide +kernel) hCount hG hSmall

#print axioms core45_far_five_large_conditional_eleven_ceilings
#print axioms core45_near_five_large_conditional_eleven_ceilings

end OMA.Erdos1052Z11FiveLargeConditionalElevenCeilings
