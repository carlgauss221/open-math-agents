import Erdos1052Z11FarNineWeight327AtTwenty
import Erdos1052Z11SingleNonseed2446BaseAtTwenty
import Erdos1052Z11SeedFreePrefixTailAt2446
import Erdos1052Z11FarPrefixSeedsBelow2764

namespace OMA.Erdos1052Z11FarOnlyOneSmallSeedAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineWeight327AtTwenty
  (core45_far_nine_small_prefix_weight_le_327_at_twenty)
open OMA.Erdos1052Z11SingleNonseed2446BaseAtTwenty
  (core45_single_large_nonseed_2446_base_at_twenty)
open OMA.Erdos1052Z11SeedFreePrefixTailAt2446 (core45_seed_free_prefix_2446_tail_bounds)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764
  (far_prefix_prime_not_dvd_binary_below_2764 far_prefix_prime_not_dvd_eleven_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000

/-- At eleven exponent 2446 the far profiles have one small binary seed
factor and four small exteriors outside the ordered prefix and both seeds. -/
theorem core45_far_only_one_small_seed_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2446) :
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
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W := ∑ p ∈ S, w p
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      T.card = 20 ∧ S.card = 14 ∧ K.card = 1 ∧ (S.filter (fun p => p ∣ X)).card = 1 ∧
      (∀ p ∈ S, ¬ p ∣ Y) ∧ W ≤ 860 ∧
      ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧ U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 327 ∧
        let R := S \ (U ∪ K)
        let WR := ∑ p ∈ R, w p
        R.card = 4 ∧ WR ≤ 532 ∧ W = (∑ p ∈ U, w p) + 1 + WR ∧
        ∃ r, N = {r} ∧ w r ≤ 4195 ∧ m = W + 384 + w r ∧
          ((m = 5314 ∧ 735 ≤ W ∧ 407 ≤ WR ∧ 4070 ≤ w r) ∨
            (m = 5318 ∧ 739 ≤ W ∧ 411 ≤ WR ∧ 4074 ≤ w r)) := by
  intro P T G S m e N X Y K w W hCount hG hOne
  obtain ⟨hTwenty, hSCard, _, r, hrN, _, hrHi, hmW⟩ :=
    core45_single_large_nonseed_2446_base_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  change (m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W) at hmW
  have hmCases : m = 5314 ∨ m = 5318 := hmW.imp And.left And.left
  have hWLo : m + 735 ≤ W + 5314 := by
    rcases hmW with ⟨hm, hW⟩ | ⟨hm, hW⟩ <;> omega
  obtain ⟨U, hUS, hUCard, hUW, hCatalog⟩ :=
    core45_far_nine_small_prefix_weight_le_327_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG
  change (∑ p ∈ U, w p) ≤ 327 at hUW
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hHalfTables : m / 2 ∈ binaryHalvesThrough2558 ∧ m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hmCases with hm | hm <;> rw [hm] <;> decide +kernel
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  have hDisjoint : Disjoint U K := by
    refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
    rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
    · have hNoX := far_prefix_prime_not_dvd_binary_below_2764
        (hCatalog p hpU) hHalfTables.1 (hPrime p (hUS hpU))
      rw [hmEq] at hNoX
      exact hNoX hpX
    · exact far_prefix_prime_not_dvd_eleven_below_2764 (hCatalog p hpU) (Or.inr (Or.inl he)) hpY
  let R := S \ (U ∪ K)
  let WR := ∑ p ∈ R, w p
  obtain ⟨hKLo, hKHi, _, hRCard, hSum, _, _, hFour, hThree, _⟩ :=
    core45_seed_free_prefix_2446_tail_bounds h hS hm4 he4 hb hCore he hTwenty hG hmCases hUS hDisjoint
      (Or.inl ⟨hUCard, hUW.trans (by decide : 327 ≤ 361)⟩) hWLo
  change 1 ≤ K.card at hKLo
  change K.card ≤ 2 at hKHi
  change R.card = 14 - U.card - K.card at hRCard
  change W = (∑ p ∈ U, w p) + K.card + WR at hSum
  change R.card = 4 → WR ≤ 532 at hFour
  change R.card = 3 → WR ≤ 405 at hThree
  have hLow : 735 ≤ W := by rcases hmW with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
  have hKOne : K.card = 1 := by
    by_contra hNotOne
    have hRThree : R.card = 3 := by omega
    have hRest := hThree hRThree
    omega
  have hRFour : R.card = 4 := by omega
  have hRest := hFour hRFour
  have hWCap : W ≤ 860 := by omega
  rw [hKOne] at hSum
  obtain ⟨x, hxS, hxX⟩ := core45_small_binary_seed_prime_of_early_halves
    h hS hm4 he4 hb hCore hCount hG hHalfTables.2
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxS, Or.inl hxX⟩
  have hOnly (p : ℕ) (hp : p ∈ K) : p = x := by
    obtain ⟨q, hK⟩ := Finset.card_eq_one.mp hKOne
    rw [hK, Finset.mem_singleton] at hp hxK
    exact hp.trans hxK.symm
  have hNoY (p : ℕ) (hp : p ∈ S) : ¬ p ∣ Y := by
    intro hpY
    have hpK : p ∈ K := Finset.mem_filter.mpr ⟨hp, Or.inr hpY⟩
    rw [hOnly p hpK] at hpY
    have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    change Nat.Coprime X Y at hCoprime
    have hDvd := Nat.dvd_gcd hxX hpY
    rw [hCoprime.gcd_eq_one] at hDvd
    exact (hPrime x hxS).ne_one (Nat.dvd_one.mp hDvd)
  have hXCard : (S.filter (fun p => p ∣ X)).card = 1 := by
    apply le_antisymm
    · rw [← hKOne]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpS, hpX⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, Or.inl hpX⟩
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxX⟩⟩
  change N = {r} at hrN
  change w r ≤ 4195 at hrHi
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hrN, Finset.sum_singleton] at hVal
  have hTerminal : m = W + 384 + w r := by omega
  have hCases : (m = 5314 ∧ 735 ≤ W ∧ 407 ≤ WR ∧ 4070 ≤ w r) ∨
      (m = 5318 ∧ 739 ≤ W ∧ 411 ≤ WR ∧ 4074 ≤ w r) := by
    rcases hmW with ⟨hm, hW⟩ | ⟨hm, hW⟩
    · exact Or.inl ⟨hm, hW, by omega, by omega⟩
    · exact Or.inr ⟨hm, hW, by omega, by omega⟩
  exact ⟨hTwenty, hSCard, hKOne, hXCard, hNoY, hWCap, U, hUS, hDisjoint, hUCard, hUW,
    hRFour, hRest, hSum, r, hrN, hrHi, hTerminal, hCases⟩

#print axioms core45_far_only_one_small_seed_at_2446

end OMA.Erdos1052Z11FarOnlyOneSmallSeedAt2446
