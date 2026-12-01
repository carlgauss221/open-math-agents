import Erdos1052Z11NearTenPrefixWeight457
import Erdos1052Z11FarOnlyOneSmallSeedAt2446
import Erdos1052Z11SingleNonseed2446BaseAtTwenty
import Erdos1052Z11SeedFreePrefixTailAt2446
import Erdos1052Z11NearTenSeedExclusionAt2446

namespace OMA.Erdos1052Z11NearOnlyOneSmallSeedAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearTenPrefixWeight457 (core45_near_ten_small_prefix_weight_le_457)
open OMA.Erdos1052Z11FarOnlyOneSmallSeedAt2446 (core45_far_only_one_small_seed_at_2446)
open OMA.Erdos1052Z11SingleNonseed2446BaseAtTwenty
  (core45_single_large_nonseed_2446_base_at_twenty)
open OMA.Erdos1052Z11SeedFreePrefixTailAt2446 (core45_seed_free_prefix_2446_tail_bounds)
open OMA.Erdos1052Z11NearTenSeedExclusionAt2446 (core45_near_prefix_insert_seed_free_at_2446)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000

/-- At eleven exponent 2446 the close profiles have one small binary seed
factor and three small exteriors outside the ordered prefix and both seeds. -/
theorem core45_near_only_one_small_seed_at_2446 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he : n.factorization 11 = 2446) :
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
      (∀ p ∈ S, ¬ p ∣ Y) ∧ W ≤ 863 ∧
      ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧ U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 457 ∧
        let R := S \ (U ∪ K)
        let WR := ∑ p ∈ R, w p
        R.card = 3 ∧ WR ≤ 405 ∧ W = (∑ p ∈ U, w p) + 1 + WR ∧
        ∃ r, N = {r} ∧ w r ≤ 4195 ∧ m = W + 384 + w r ∧
          ((m = 5314 ∧ 735 ≤ W ∧ 277 ≤ WR ∧ 4067 ≤ w r) ∨
            (m = 5318 ∧ 739 ≤ W ∧ 281 ≤ WR ∧ 4071 ≤ w r)) := by
  intro P T G S m e N X Y K w W hCount hG hOne
  obtain ⟨hTwenty, hSCard, _, r, hrN, _, hrHi, hmW⟩ :=
    core45_single_large_nonseed_2446_base_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  change (m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W) at hmW
  have hmCases : m = 5314 ∨ m = 5318 := hmW.imp And.left And.left
  have hWLo : m + 735 ≤ W + 5314 := by
    rcases hmW with ⟨hm, hW⟩ | ⟨hm, hW⟩ <;> omega
  obtain ⟨A, hAS, hACard, hcA, hCatalog, z, hz, hMin, hUW⟩ :=
    core45_near_ten_small_prefix_weight_le_457 h hS hm4 he4 hb hCore hc hcD hCount hG
  let U := insert z A
  change (∑ p ∈ U, w p) ≤ 457 at hUW
  have hsCases : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
  have hDisjoint : Disjoint U K :=
    core45_near_prefix_insert_seed_free_at_2446 h hS hm4 he4 hb hCore hc
      he hsCases hAS hcA hCatalog hz hMin
  obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
  have hUS : U ⊆ S := Finset.insert_subset hzS hAS
  have hUCard : U.card = 10 := by
    change (insert z A).card = 10
    rw [Finset.card_insert_of_notMem hzA, hACard]
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hHalfTable : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  let R := S \ (U ∪ K)
  let WR := ∑ p ∈ R, w p
  obtain ⟨hKLo, hKHi, _, hRCard, hSum, _, _, _, hThree, hTwo⟩ :=
    core45_seed_free_prefix_2446_tail_bounds h hS hm4 he4 hb hCore he hTwenty hG hmCases hUS hDisjoint
      (Or.inr ⟨hUCard, hUW.trans (by decide : 457 ≤ 488)⟩) hWLo
  change 1 ≤ K.card at hKLo
  change K.card ≤ 2 at hKHi
  change R.card = 14 - U.card - K.card at hRCard
  change W = (∑ p ∈ U, w p) + K.card + WR at hSum
  change R.card = 3 → WR ≤ 405 at hThree
  change R.card = 2 → WR ≤ 275 at hTwo
  have hLow : 735 ≤ W := by rcases hmW with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
  have hKOne : K.card = 1 := by
    by_contra hNotOne
    have hRTwo : R.card = 2 := by omega
    have hRest := hTwo hRTwo
    omega
  have hRThree : R.card = 3 := by omega
  have hRest := hThree hRThree
  have hWCap : W ≤ 863 := by omega
  rw [hKOne] at hSum
  obtain ⟨x, hxS, hxX⟩ := core45_small_binary_seed_prime_of_early_halves
    h hS hm4 he4 hb hCore hCount hG hHalfTable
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
  have hCases : (m = 5314 ∧ 735 ≤ W ∧ 277 ≤ WR ∧ 4067 ≤ w r) ∨
      (m = 5318 ∧ 739 ≤ W ∧ 281 ≤ WR ∧ 4071 ≤ w r) := by
    rcases hmW with ⟨hm, hW⟩ | ⟨hm, hW⟩
    · exact Or.inl ⟨hm, hW, by omega, by omega⟩
    · exact Or.inr ⟨hm, hW, by omega, by omega⟩
  exact ⟨hTwenty, hSCard, hKOne, hXCard, hNoY, hWCap, U, hUS, hDisjoint, hUCard, hUW,
    hRThree, hRest, hSum, r, hrN, hrHi, hTerminal, hCases⟩

/-- At eleven exponent 2446, exactly one small exterior supplies either
normalized seed across both close and far profiles, and it supplies the binary seed. -/
theorem core45_only_one_small_seed_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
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
      (∀ p ∈ S, ¬ p ∣ Y) ∧ W ≤ 863 ∧
      ∃ r, N = {r} ∧ w r ≤ 4195 ∧ m = W + 384 + w r ∧
        ((m = 5314 ∧ 735 ≤ W ∧ 4067 ≤ w r) ∨ (m = 5318 ∧ 739 ≤ W ∧ 4071 ≤ w r)) := by
  intro P T G S m e N X Y K w W hCount hG hOne
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨hT, hSCard, hK, hX, hY, hW, _, _, _, _, _, _, _, _, r, hr, hrHi, hmEq, hCases⟩ :=
      core45_near_only_one_small_seed_at_2446 h hS hm4 he4 hb hCore hc hcD he hCount hG hOne
    exact ⟨hT, hSCard, hK, hX, hY, hW, r, hr, hrHi, hmEq,
      hCases.imp (fun ⟨hm, hLow, _, hrl⟩ => ⟨hm, hLow, hrl⟩)
        (fun ⟨hm, hLow, _, hrl⟩ => ⟨hm, hLow, hrl⟩)⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    obtain ⟨hT, hSCard, hK, hX, hY, hW, _, _, _, _, _, _, _, _, r, hr, hrHi, hmEq, hCases⟩ :=
      core45_far_only_one_small_seed_at_2446 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne
    exact ⟨hT, hSCard, hK, hX, hY, hW.trans (by decide : 860 ≤ 863), r, hr, hrHi, hmEq,
      hCases.imp (fun ⟨hm, hLow, _, hrl⟩ => ⟨hm, hLow, (by decide : 4067 ≤ 4070).trans hrl⟩)
        (fun ⟨hm, hLow, _, hrl⟩ => ⟨hm, hLow, (by decide : 4071 ≤ 4074).trans hrl⟩)⟩

#print axioms core45_near_only_one_small_seed_at_2446
#print axioms core45_only_one_small_seed_at_2446

end OMA.Erdos1052Z11NearOnlyOneSmallSeedAt2446
