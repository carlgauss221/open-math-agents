import Erdos1052Z11NineTwoNonseedValuationResidues
import Erdos1052Z11NineTwoNonseedValuationMinima
import Erdos1052Z11NineTwoNonseedValuationOrderConstants
import Erdos1052Z11NineTwoNonseedElevenCaps
import Erdos1052Z11NineSingleElevenFermatCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedValuationOrders

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineTwoNonseedDirectCofactors (core45_nine_two_nonseed_direct_cofactors)
open OMA.Erdos1052Z11NineTwoNonseedElevenCaps (core45_nine_two_nonseeds_eleven_caps)
open OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound (two_direct_nonseeds_eleven_power_lt)
open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants
open OMA.Erdos1052Z11NineSingleElevenFermatCut (core45_nine_single_eleven_exp_ge_10002)
open OMA.Erdos1052Z11NineTwoNonseedValuationResidues
open OMA.Erdos1052Z11NineTwoNonseedValuationMinima
open OMA.Erdos1052Z11NineTwoNonseedValuationOrderConstants
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

private theorem no_partner_with_both_small_weights {e m p q A F k : ℕ}
    (hm : 14298 ≤ m)
    (hBudget : m ≤ 1446 + (padicValNat 2 (p + 1) + padicValNat 2 (q + 1)))
    (hCap : A * F ≤ 10 ^ 508) (hqTwo : padicValNat 2 (q + 1) ≤ 1712)
    (hqEleven : padicValNat 11 (q + 1) ≤ 490)
    (hShape : q + 1 = 2 ^ padicValNat 2 (q + 1) * 11 ^ k * F)
    (hRaw : 244 * A * p * q = 11 ^ e + 123)
    (hResidue : (11 : ℕ) ^ e % 2 ^ 5121 + (244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 490 + 123) < 2 ^ 5121) :
    False := by
  have hElevenPrime : Nat.Prime 11 := by decide
  have hDvd : (11 : ℕ) ^ k ∣ q + 1 := by
    rw [hShape]
    exact ((dvd_refl ((11 : ℕ) ^ k)).mul_left _).mul_right F
  have hk := (hElevenPrime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp hDvd
  rw [Nat.factorization_def _ hElevenPrime] at hk
  have hpTwo := large_binary_weight_le_5118_of_small_partner hCap hqTwo (hk.trans hqEleven)
    hShape hRaw hResidue
  have hmHi : m ≤ 8276 := hBudget.trans
    (Nat.add_le_add_left (Nat.add_le_add hpTwo hqTwo) 1446)
  exact (by decide : ¬ (14298 : ℕ) ≤ 8276) (hm.trans hmHi)

private theorem weight_after_split {m a b : ℕ}
    (hBudget : m ≤ 1446 + (a + b)) (hMin : a ≤ 1712) : m - 3158 ≤ b := by
  omega

/-- The two directly supplied nonseeds have opposite strict orders
by their binary and eleven successor valuations. -/
theorem core45_nine_two_nonseeds_opposite_valuation_orders {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let v (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      14298 ≤ m ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → 14442 ≤ m) ∧
        ∃ r s, N = {r, s} ∧ w r < w s ∧ v s < v r ∧
          w r ≤ 1712 ∧ v s ≤ 490 ∧ m - 3158 ≤ w s := by
  intro P T G m e Y E N w v hCount hNine hOne hTwo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, s, hrs, hPair⟩ := Finset.card_eq_two.mp hTwo
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hNPos (p : ℕ) (hp : p ∈ N) : 0 < p :=
    (hPrimeT p (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp : p ∈ G))).pos
  have hr := hNPos r (hPair.symm ▸ Finset.mem_insert_self _ _)
  have hs := hNPos s (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨_, _, hSCard, hSmall, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSCard hSmall
  have hSmallWeight : (∑ p ∈ S, w p) ≤ 1060 :=
    small_successor_sum_le (size := 11) (by omega)
      (fun p hp => (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos) hSmall (by decide +kernel)
  have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
  have hrNotS : r ∉ ({s} : Finset ℕ) := fun hMem => hrs (Finset.mem_singleton.mp hMem)
  rw [hNine, hTwo, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hBalance
  have hBudget : m ≤ 1446 + (w r + w s) := by omega
  have hBudgetSwap : m ≤ 1446 + (w s + w r) := by simpa only [Nat.add_comm (w s) (w r)] using hBudget
  have hWeight : w r + w s ≤ m - 386 := by omega
  have heLo : 10002 ≤ e := core45_nine_single_eleven_exp_ge_10002 h hS hm4 he4 hb hCore hCount hNine hOne
  have heHi : e ≤ 125266 :=
    (core45_nine_two_nonseeds_eleven_caps h hS hm4 he4 hb hCore hCount hNine hOne hTwo).2.1
  have htLo : 5001 ≤ e / 2 := by omega
  have htHi : e / 2 ≤ 62633 := by omega
  have heEven : 2 * (e / 2) = e := by omega
  have hNegative := two_nonseed_negative_residue htLo htHi
  have hPositive := two_nonseed_positive_residue htLo htHi
  rw [heEven] at hNegative hPositive
  obtain ⟨A, D, F, j, k, hA, hD, hF, hCap, hFarCap, hYShape, hR, hSShape⟩ :=
    core45_nine_two_nonseed_direct_cofactors h hS hm4 he4 hb hCore hCount hNine hOne hPair hrs
  have hRaw := raw_eleven_product he4 hYShape
  have hRawSwap : 244 * A * s * r = 11 ^ e + 123 :=
    (by ac_rfl : 244 * A * s * r = 244 * A * r * s).trans hRaw
  have hPower := two_direct_nonseeds_eleven_power_lt (C := 10 ^ 508) (L := 490) (q := m - 386)
    hr hs hA hD hF hCap near_correction_lt_eleven_pow_491 ((by decide : 491 ≤ 10002).trans heLo)
    hWeight hRaw hR hSShape
  have hmLo := binary_ge_14298_of_eleven_power hm4 heLo hPower
  have hmFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : 14442 ≤ m :=
    binary_ge_14442_of_eleven_power hm4 heLo
      (two_direct_nonseeds_eleven_power_lt (C := 10 ^ 487) (L := 469) (q := m - 386)
        hr hs hA hD hF (hFarCap hAbsent) far_correction_lt_eleven_pow_470
        ((by decide : 470 ≤ 10002).trans heLo) hWeight hRaw hR hSShape)
  have hAD : A * D ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hAF : A * F ≤ 10 ^ 508 := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := by ac_rfl
    _ ≤ _ := hCap
  have hACap : A ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hD).trans hAD
  have hMinTwo : min (w r) (w s) ≤ 1712 :=
    two_direct_nonseeds_binary_min_le_1712 hr hs hA hACap hRaw hNegative
  have hMinEleven : min (v r) (v s) ≤ 490 :=
    two_direct_nonseeds_eleven_min_le_490 hr hs hA hACap hRaw ((by decide : 491 ≤ 10002).trans heLo)
  have hRNotBoth (hTwoOrder : w r ≤ w s) (hElevenOrder : v r ≤ v s) : False :=
    no_partner_with_both_small_weights hmLo hBudgetSwap hAD
      (by simpa only [min_eq_left hTwoOrder] using hMinTwo)
      (by simpa only [min_eq_left hElevenOrder] using hMinEleven)
      hR hRawSwap hPositive
  have hSNotBoth (hTwoOrder : w s ≤ w r) (hElevenOrder : v s ≤ v r) : False :=
    no_partner_with_both_small_weights hmLo hBudget hAF
      (by simpa only [min_eq_right hTwoOrder] using hMinTwo)
      (by simpa only [min_eq_right hElevenOrder] using hMinEleven)
      hSShape hRaw hPositive
  refine ⟨hmLo, hmFar, ?_⟩
  rcases le_total (w r) (w s) with hTwoOrder | hTwoOrder
  · have hElevenOrder : v s < v r := lt_of_not_ge (hRNotBoth hTwoOrder)
    have hTwoStrict : w r < w s := lt_of_not_ge (fun hGe => hSNotBoth hGe hElevenOrder.le)
    have hrTwo : w r ≤ 1712 := by simpa only [min_eq_left hTwoOrder] using hMinTwo
    have hsEleven : v s ≤ 490 := by simpa only [min_eq_right hElevenOrder.le] using hMinEleven
    exact ⟨r, s, hPair, hTwoStrict, hElevenOrder, hrTwo, hsEleven, weight_after_split hBudget hrTwo⟩
  · have hElevenOrder : v r < v s := lt_of_not_ge (hSNotBoth hTwoOrder)
    have hTwoStrict : w s < w r := lt_of_not_ge (fun hGe => hRNotBoth hGe hElevenOrder.le)
    have hsTwo : w s ≤ 1712 := by simpa only [min_eq_right hTwoOrder] using hMinTwo
    have hrEleven : v r ≤ 490 := by simpa only [min_eq_left hElevenOrder.le] using hMinEleven
    exact ⟨s, r, hPair.trans (Finset.pair_comm r s), hTwoStrict, hElevenOrder, hsTwo, hrEleven,
      weight_after_split hBudgetSwap hsTwo⟩

#print axioms core45_nine_two_nonseeds_opposite_valuation_orders

end OMA.Erdos1052Z11NineTwoNonseedValuationOrders
