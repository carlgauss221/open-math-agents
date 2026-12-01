import Erdos1052Z11NearSixLargeMiddleBinaryCatalog
import Erdos1052Z11SaturatedSmallElevenLink
import Erdos1052Z11FarSixLargeElevenLowerBound1574
import Erdos1052Z11NearSixLargeElevenLowerBound1214
import Erdos1052Z11NearMiddleElevenLinkChecks

namespace OMA.Erdos1052Z11NearSixLargeElevenLowerBound1574

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearSixLargeMiddleBinaryCatalog (core45_near_six_large_middle_binary_halves)
open OMA.Erdos1052Z11NearMiddleElevenPacking (core45_near_middle_eight_seed_packing_at_1214_or_1294)
open OMA.Erdos1052Z11FarSixLargeMiddleBinaryCatalog (farMiddleBinaryHalves)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11SixLargeMiddleElevenThreeNonseeds (core45_six_large_middle_eleven_seed_cases)
open OMA.Erdos1052Z11SaturatedSmallElevenLink (core45_exists_saturated_small_eleven_link)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11NearMiddleElevenLinkChecks (near_middle_eleven_link_not_dvd)
open OMA.Erdos1052Z11NearSixLargeElevenLowerBound1214 (core45_six_large_eleven_ge_1214)
open OMA.Erdos1052Z11FarSixLargeElevenLowerBound1574 (core45_far_six_large_eleven_ge_1574)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

private theorem checked_middle_halves :
    farMiddleBinaryHalves.all (fun s => decide (s ∈ binaryHalvesThrough1294)) = true := by
  decide +kernel

/-- Saturation at the two middle exponents forces a small eleven-seed
prime linked to a prior prime. The checked successor forms exclude it. -/
theorem core45_near_six_large_middle_eleven_impossible {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → 1198 ≤ e → e < 1574 → False := by
  intro P T G e hCount hG heLo heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  obtain ⟨he, hB, hE, _⟩ := core45_six_large_middle_eleven_seed_cases
    h hS hm4 he4 hb hCore hCount hG heLo heHi
  change e = 1214 ∨ e = 1294 at he
  have hs := core45_near_six_large_middle_binary_halves
    h hS hm4 he4 hb hCore hc hcD hCount hG heLo heHi
  have hsTable : m / 2 ∈ binaryHalvesThrough1294 :=
    of_decide_eq_true (List.all_eq_true.mp checked_middle_halves _ hs)
  obtain ⟨U, hUS, _, hcU, hUHi, hUCat, _, _, hKR, hRCard, hKCard, hSupply, hCoverage⟩ :=
    core45_near_middle_eight_seed_packing_at_1214_or_1294
      h hS hm4 he4 hb hCore hc hcD hCount hG hB hE hsTable he
  let R := S \ U
  change R.card = 6 at hRCard
  change K.card = 3 at hKCard
  have hSat : R.card = 2 * K.card := by rw [hRCard, hKCard]
  have hYComp : ¬ Y.Prime := (eleven_seed_composite_through_1294 (Or.inr he)).2
  have hYSmall : (S.filter (fun p => p ∣ Y)).Nonempty :=
    core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE hYComp
  have ht : e / 2 = 607 ∨ e / 2 = 647 := by omega
  have htPrime : (e / 2).Prime := by rcases ht with ht | ht <;> rw [ht] <;> norm_num
  obtain ⟨r, x, a, k, j, F, H, ha, hrEq, hxEq, hF, hH, hrLo, hrHi, hxHi, hxOrder, hxRaw⟩ :=
    core45_exists_saturated_small_eleven_link h hS hm4 he4 hb hCore hc hcD htPrime
      hUS hcU hUHi hUCat hKR hSat hSupply hCoverage hYSmall
  have heTwice : 2 * (e / 2) = e := by omega
  change x ∣ 1 + 11 ^ e at hxRaw
  rw [← heTwice] at hxRaw
  exact near_middle_eleven_link_not_dvd hb ht ha hrEq hF hxEq hH hrLo hrHi hxHi hxOrder hxRaw

/-- Either profile with at most twenty exteriors and exactly six large
ones has eleven exponent at least 1574. -/
theorem core45_six_large_eleven_ge_1574 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1574 ≤ n.factorization 11 := by
  intro P T G hCount hG
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    have heLo := core45_six_large_eleven_ge_1214 h hS hm4 he4 hb hCore hCount hG
    by_contra! heHi
    exact core45_near_six_large_middle_eleven_impossible h hS hm4 he4 hb hCore hc hcD
      hCount hG (by omega) heHi
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact core45_far_six_large_eleven_ge_1574 h hS hm4 he4 hb hCore hAbsent hCount hG

#print axioms core45_six_large_eleven_ge_1574
#print axioms core45_near_six_large_middle_eleven_impossible

end OMA.Erdos1052Z11NearSixLargeElevenLowerBound1574
