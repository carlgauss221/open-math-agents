import Erdos1052Z11FarLowerTwoBinaryOneEleven
import Erdos1052Z11FarHighBinaryClosure
import Erdos1052Z11FarShortElevenRefinement
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerTwoBinaryCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerTwoBinaryOneEleven (core45_far_e_lt_1919_of_two_binary_one_eleven_at_26530)
open OMA.Erdos1052Z11FarHighBinaryClosure (core45_far_no_single_large_eleven_of_refined_half)
open OMA.Erdos1052Z11FarShortElevenRefinement (core45_far_short_eleven_refinement_of_exp_bound)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_far_eighteen_eleven_half_cases)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- If there are exactly two large binary seed primes and the binary exponent
is at least 26530, at least two large primes divide the eleven seed. -/
theorem core45_far_two_large_eleven_of_two_binary_at_26530 {n b : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → 2 ≤ E.card := by
  intro P T G m e X Y B E hCount hm hB
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨htLo, htCases⟩ := core45_far_eighteen_eleven_half_cases h hS hm4 he4 hb hCore hAbsent hCount
  change 191 ≤ e / 2 at htLo
  change (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at htCases
  have heLo : 382 ≤ e := by omega
  have hProductS : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYBig : 10 ^ 284 < Y := by
    dsimp only [Y]
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
    have hComp : (10 ^ 284 + 1) * (122 : ℕ) ≤ 11 ^ 382 := by decide +kernel
    exact (hComp.trans (Nat.pow_le_pow_right (by decide) heLo)).trans (Nat.le_add_left _ 1)
  obtain ⟨y, hy, hyY⟩ := exists_factor_outside_prefix (show S ⊆ T from Finset.filter_subset _ _)
    hPrimeT hY (hProductS.trans_lt hYBig)
  have hyG : y ∈ G := by
    obtain ⟨hyT, hyOut⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_filter.mpr ⟨hyT, lt_of_not_ge fun hyLo => hyOut (Finset.mem_filter.mpr ⟨hyT, hyLo⟩)⟩
  have hEPos : 0 < E.card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyG, hyY⟩⟩
  by_contra! hETooSmall
  have hE : E.card = 1 := by omega
  have heShort := core45_far_e_lt_1919_of_two_binary_one_eleven_at_26530
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hE
  change e < 1919 at heShort
  have htPrime : (e / 2).Prime := htCases.resolve_right (by omega)
  have htMem := core45_far_short_eleven_refinement_of_exp_bound h hS hm4 he4 hb hCore heShort htPrime
  exact core45_far_no_single_large_eleven_of_refined_half h hS hm4 he4 hb hCore hAbsent hCount hE htPrime htMem

#print axioms core45_far_two_large_eleven_of_two_binary_at_26530

end OMA.Erdos1052Z11FarLowerTwoBinaryCounts
