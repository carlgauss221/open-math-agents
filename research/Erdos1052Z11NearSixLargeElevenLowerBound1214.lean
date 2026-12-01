import Erdos1052Z11NearEightSeedPackingAt1138
import Erdos1052Z11SaturatedSmallElevenLink
import Erdos1052Z11NearElevenLink1138
import Erdos1052Z11Core45NearSixLargeShortElevenLowerBound
import Erdos1052Z11FarSixLargeElevenLowerBound1574
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeElevenLowerBound1214

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearEightSeedPackingAt1138 (core45_near_eight_seed_packing_at_1138)
open OMA.Erdos1052Z11SaturatedSmallElevenLink (core45_exists_saturated_small_eleven_link)
open OMA.Erdos1052Z11NearElevenLink1138 (near_eleven_link_not_dvd_at_1138)
open OMA.Erdos1052Z11Core45NearSixLargeShortElevenLowerBound (core45_six_large_eleven_ge_1138)
open OMA.Erdos1052Z11FarSixLargeElevenLowerBound1574 (core45_far_six_large_eleven_ge_1574)
open OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294 (core45_six_large_twenty_eleven_cases_1198_to_1574)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (eleven_seed_composite_through_1294)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

/-- A small eleven-seed divisor at exponent 1138 has a successor divisor in
the saturated tail, which its checked successor form rules out. -/
theorem core45_near_six_large_eleven_ne_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → n.factorization 11 ≠ 1138 := by
  intro P T G hCount hG he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change e = 1138 at he
  obtain ⟨U, hUS, _, hcU, hUHi, hUCat, _, _, hKR, hRCard, hKCard, hSupply, hCoverage⟩ :=
    core45_near_eight_seed_packing_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  let R := S \ U
  change R.card = 6 at hRCard
  change K.card = 3 at hKCard
  have hSat : R.card = 2 * K.card := by rw [hRCard, hKCard]
  have hE := (core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore hCount hG
    (show 1138 ≤ e by omega) (show e < 1198 by omega)).2.1
  have hYComp : ¬ Y.Prime := (eleven_seed_composite_through_1294 (Or.inl he)).2
  have hYSmall : (S.filter (fun p => p ∣ Y)).Nonempty :=
    core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE hYComp
  have htPrime : (e / 2).Prime := by rw [he]; norm_num
  obtain ⟨r, x, a, k, j, F, H, ha, hrEq, hxEq, hF, hH, hrLo, hrHi, hxHi, hxOrder, hxRaw⟩ :=
    core45_exists_saturated_small_eleven_link h hS hm4 he4 hb hCore hc hcD htPrime
      hUS hcU hUHi hUCat hKR hSat hSupply hCoverage hYSmall
  change 4 * (e / 2) ∣ x - 1 at hxOrder
  change x ∣ 1 + 11 ^ e at hxRaw
  rw [he] at hxOrder hxRaw
  exact near_eleven_link_not_dvd_at_1138 hb ha hrEq hF hxEq hH hrLo hrHi hxHi hxOrder hxRaw

/-- The close profiles with six large exteriors have eleven exponent at least 1214. -/
theorem core45_near_six_large_eleven_ge_1214 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1214 ≤ n.factorization 11 := by
  intro P T G hCount hG
  let e := n.factorization 11
  change 1214 ≤ e
  by_contra! heHi
  have heLo : 1138 ≤ e := core45_six_large_eleven_ge_1138 h hS hm4 he4 hb hCore hCount hG
  by_cases heClose : e < 1198
  · have he : e = 1138 :=
      (core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore hCount hG heLo heClose).2.2.2
    exact core45_near_six_large_eleven_ne_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  · have he := core45_six_large_twenty_eleven_cases_1198_to_1574 h hS hm4 he4 hb hCore
      hCount hG (show 1198 ≤ e by omega) (show e < 1574 by omega)
    change e = 1214 ∨ e = 1294 at he
    omega

/-- Either profile forces eleven exponent at least 1214 at the six-large frontier. -/
theorem core45_six_large_eleven_ge_1214 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1214 ≤ n.factorization 11 := by
  intro P T G hCount hG
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    exact core45_near_six_large_eleven_ge_1214 h hS hm4 he4 hb hCore hc hcD hCount hG
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact (by decide : 1214 ≤ 1574).trans
      (core45_far_six_large_eleven_ge_1574 h hS hm4 he4 hb hCore hAbsent hCount hG)

#print axioms core45_near_six_large_eleven_ne_1138
#print axioms core45_near_six_large_eleven_ge_1214
#print axioms core45_six_large_eleven_ge_1214

end OMA.Erdos1052Z11NearSixLargeElevenLowerBound1214
