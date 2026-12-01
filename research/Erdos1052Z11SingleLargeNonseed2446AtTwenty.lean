import Erdos1052Z11SingleNonseed2446BaseAtTwenty
import Erdos1052Z11SeedFreePrefix2446AtTwenty
import Erdos1052Z11SeedFreePrefixTailAt2446

namespace OMA.Erdos1052Z11SingleLargeNonseed2446AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseed2446BaseAtTwenty (core45_single_large_nonseed_2446_base_at_twenty)
open OMA.Erdos1052Z11SeedFreePrefix2446AtTwenty (core45_seed_free_prefix_2446_at_twenty)
open OMA.Erdos1052Z11SeedFreePrefixTailAt2446 (core45_seed_free_prefix_2446_tail_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000

/-- At exponent 2446, the exact exterior count and the two binary exponents
bound the number of small seed factors and the remaining successor weights. -/
theorem core45_single_large_nonseed_2446_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W := ∑ p ∈ S, w p
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      T.card = 20 ∧ S.card = 14 ∧ W ≤ 1020 ∧
      ((m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W)) ∧
      1 ≤ K.card ∧ K.card ≤ 2 ∧ (∀ p ∈ K, w p = 1) ∧
      ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 361 ∨
          (∃ c ∈ closePrimes, c ∣ n) ∧ U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 488) ∧
        let R := S \ (U ∪ K)
        let WR := ∑ p ∈ R, w p
        R.card = 14 - U.card - K.card ∧ W = (∑ p ∈ U, w p) + K.card + WR ∧
          (U.card = 9 → m + 374 ≤ WR + K.card + 5314) ∧
          (U.card = 10 → m + 247 ≤ WR + K.card + 5314) ∧
          (R.card = 4 → WR ≤ 532) ∧ (R.card = 3 → WR ≤ 405) ∧ (R.card = 2 → WR ≤ 275) ∧
          ∃ r, N = {r} ∧ 3910 ≤ w r ∧ w r ≤ 4195 ∧ m = W + 384 + w r ∧
            (K.card = 1 → m ≤ w r + 1278) ∧
            (K.card = 2 → U.card = 9 → m ≤ w r + 1152) ∧
            (K.card = 2 → U.card = 10 → m ≤ w r + 1149) := by
  intro P T S G m e N K w W hCount hG hOne
  obtain ⟨hTwenty, hSCard, hWHi, r, hrN, hrLo, hrHi, hmW⟩ :=
    core45_single_large_nonseed_2446_base_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  change (m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W) at hmW
  have hmCases : m = 5314 ∨ m = 5318 := hmW.imp And.left And.left
  have hWLo : m + 735 ≤ W + 5314 := by rcases hmW with ⟨hm, hW⟩ | ⟨hm, hW⟩ <;> omega
  obtain ⟨U, hUS, hDisjoint, hProfile⟩ :=
    core45_seed_free_prefix_2446_at_twenty h hS hm4 he4 hb hCore he hmCases hCount hG
  have hPrefix : (U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 361) ∨
      (U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 488) := hProfile.imp And.right And.right
  obtain ⟨hKLo, hKHi, hKWeight, hRCard, hSum, hFarLower, hNearLower, hFour, hThree, hPair⟩ :=
    core45_seed_free_prefix_2446_tail_bounds h hS hm4 he4 hb hCore he
      hTwenty hG hmCases hUS hDisjoint hPrefix hWLo
  let R := S \ (U ∪ K)
  let WR := ∑ p ∈ R, w p
  change 1 ≤ K.card at hKLo
  change K.card ≤ 2 at hKHi
  change R.card = 14 - U.card - K.card at hRCard
  change W = (∑ p ∈ U, w p) + K.card + WR at hSum
  change R.card = 4 → WR ≤ 532 at hFour
  change R.card = 3 → WR ≤ 405 at hThree
  change R.card = 2 → WR ≤ 275 at hPair
  change N = {r} at hrN
  change 3910 ≤ w r at hrLo
  change w r ≤ 4195 at hrHi
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hrN, Finset.sum_singleton] at hVal
  have hTerminal : m = W + 384 + w r := by omega
  refine ⟨hTwenty, hSCard, hWHi, hmW, hKLo, hKHi, hKWeight, U, hUS, hDisjoint, hProfile,
    hRCard, hSum, hFarLower, hNearLower, hFour, hThree, hPair,
    r, hrN, hrLo, hrHi, hTerminal, ?_, ?_, ?_⟩
  · intro hK
    rcases hPrefix with ⟨hU, hUW⟩ | ⟨hU, hUW⟩
    · have hRBound := hFour (by omega)
      omega
    · have hRBound := hThree (by omega)
      omega
  · intro hK hU
    have hUW := (hPrefix.resolve_right (by omega : ¬ (U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 488))).2
    have hRBound := hThree (by omega)
    omega
  · intro hK hU
    have hUW := (hPrefix.resolve_left (by omega : ¬ (U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 361))).2
    have hRBound := hPair (by omega)
    omega

#print axioms core45_single_large_nonseed_2446_at_twenty

end OMA.Erdos1052Z11SingleLargeNonseed2446AtTwenty
