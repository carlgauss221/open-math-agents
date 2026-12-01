import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45SixLargeSeedCases

namespace OMA.Erdos1052Z11Core45SixLargeSmallElevenHeavyLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_six_large_two_nonseed_eleven_prefix_bounds
    core45_six_large_small_binary_weight_bounds core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links_of_binary_support)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed (core45_six_large_two_binary_has_large_nonseed_supplier)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- A unique large nonseed or a binary link to one of two large nonseeds
forces a heavy direct eleven link. -/
theorem core45_six_large_heavy_eleven_link_of_binary_or_single_nonseed {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 →
      (N.card = 1 ∨ (N.card = 2 ∧ ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1)) →
      ∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1 ∧ 2069 ≤ padicValNat 2 (r + 1) := by
  intro P T G m e B E N hCount hG hCase
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hSmall := (core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG).1
  change (∑ p ∈ S, w p) ≤ 1528 at hSmall
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rcases hCase with hNOne | ⟨hNTwo, hLink⟩
  · obtain ⟨r, hrN, y, hyE, _, hrDvd, _, _⟩ :=
      (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hNOne
    change r ∈ N at hrN
    have hSingle : N = {r} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrN) (by simp [hNOne])).symm
    rw [hG, hNOne, hSingle, Finset.sum_singleton] at hVal
    refine ⟨y, hyE, r, hrN, hrDvd, ?_⟩
    change 2069 ≤ w r
    omega
  · obtain ⟨p, hpB, q, hqN, hqDvd⟩ := hLink
    obtain ⟨r, hrN, y, hyE, hqr, hPair, hqWeight, _, _, _, hrDvd, _, _, _⟩ :=
      core45_six_large_two_nonseed_links_of_binary_support h hS hm4 he4 hb hCore
        hCount hG hNTwo hpB hqN hqDvd
    change N = {q, r} at hPair
    change w q ≤ m / 4 + 5 at hqWeight
    rw [hG, hNTwo, hPair, Finset.sum_pair hqr] at hVal
    refine ⟨y, hyE, r, hrN, hrDvd, ?_⟩
    change 2069 ≤ w r
    omega

/-- A short eleven exponent and at most two large nonseeds force a large
eleven factor to supply a nonseed of binary successor weight at least 2069. -/
theorem core45_six_large_eleven_exponent_or_heavy_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card ≤ 2 →
      1138 ≤ e ∨ ∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1 ∧ 2069 ≤ padicValNat 2 (r + 1) := by
  intro P T G m e E N hCount hG hNCap
  by_cases he : 1138 ≤ e
  · exact Or.inl he
  apply Or.inr
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  have hHeavy := core45_six_large_heavy_eleven_link_of_binary_or_single_nonseed
    h hS hm4 he4 hb hCore hCount hG
  have hNNonempty :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).1
  change N.Nonempty at hNNonempty
  have hNPos : 0 < N.card := Finset.card_pos.mpr hNNonempty
  by_cases hNOne : N.card = 1
  · exact hHeavy (Or.inl hNOne)
  have hNTwo : N.card = 2 := by omega
  have hOfBinary (hLink : ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1) :=
    hHeavy (Or.inr ⟨hNTwo, hLink⟩)
  by_cases hBTwo : B.card = 2
  · obtain ⟨hSProd, hmUpper, _⟩ := core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG
    obtain ⟨p, hpB, q, hqN, hqDvd, _⟩ :=
      core45_six_large_two_binary_has_large_nonseed_supplier h hS hm4 he4 hb hCore
        hCount hG hBTwo hmUpper hSProd
    exact hOfBinary ⟨p, hpB, q, hqN, hqDvd⟩
  have hCases :
      (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) :=
    core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  have hEOne : E.card = 1 := by omega
  by_cases hLink : ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1
  · exact hOfBinary hLink
  have hNoBinary : ∀ p ∈ B, ∀ q ∈ N, ¬ q ∣ p + 1 :=
    fun p hp q hq hd => hLink ⟨p, hp, q, hq, hd⟩
  have hLong := (core45_six_large_two_nonseed_eleven_prefix_bounds h hS hm4 he4 hb hCore
    hCount hG hEOne hNTwo).2.1 hNoBinary
  exact (he hLong.1).elim

#print axioms core45_six_large_heavy_eleven_link_of_binary_or_single_nonseed
#print axioms core45_six_large_eleven_exponent_or_heavy_link

end OMA.Erdos1052Z11Core45SixLargeSmallElevenHeavyLink
