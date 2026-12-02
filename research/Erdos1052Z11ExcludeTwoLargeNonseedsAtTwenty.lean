import Erdos1052Z11TwoNonseedsRequireBinaryLink
import Erdos1052Z11TwoNonseedsForceThreeBinaryAtTwenty
import Erdos1052Z11MixedSupplierDenominatorModel
import Erdos1052Z11DisjointElevenCofactorAtTwenty
import Erdos1052Z11ElevenCofactorResidueBounds
import Erdos1052Z11ElevenUpper2982AtTwenty
import Erdos1052Z11SmallElevenAndOtherNonseedWeight
import Erdos1052Z11SingleElevenThreeTailBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeTwoLargeNonseedsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SophieSourceBudget (core45_two_large_nonseeds_have_binary_link_at_twenty)
open OMA.Erdos1052Z11TwoNonseedsForceThreeBinaryAtTwenty
  (core45_two_large_nonseeds_force_three_binary_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links_of_binary_support)
open OMA.Erdos1052Z11MixedSupplierDenominatorModel (core45_three_denominator_model_of_mixed_suppliers_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds
  (core45_six_large_at_twenty_binary_bound core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_six_large_small_binary_weight_bounds core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11DisjointElevenCofactorAtTwenty (core45_eleven_cofactor_correction_at_twenty)
open OMA.Erdos1052Z11ElevenCofactorResidueBounds
  (eleven_seed_residue_lt_of_le_24190 eleven_seed_residue_lt_of_le_2982 eleven_cofactor_impossible_of_residue)
open OMA.Erdos1052Z11SingleElevenThreeTailBound
  (eleven_three_tail_cross_product_of_balance eleven_three_tail_bound_of_factored_den)
open OMA.Erdos1052Z11N3ThreeTailConstants
  (eleven_le_24190_of_factored_three_tail eleven_le_2982_of_factored_three_tail)
open OMA.Erdos1052Z11SixLargeBinaryCap8050 (core45_binary_cases_of_le_8050_at_twenty)
open OMA.Erdos1052Z11SmallElevenAndOtherNonseedWeight
  (core45_eleven_small_count_and_other_nonseed_weight_at_twenty)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 17500
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 4100

/-- The source of the remaining large nonseed is governed by two binary
residue windows. The second window excludes two large nonseeds altogether. -/
theorem core45_two_large_nonseeds_impossible_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 2 → False := by
  intro P T G m e N hCount hG hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun x => x ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun x => x ∣ Y)
  let J := S.filter (fun x => x ∣ Y)
  let s := ∏ x ∈ J, x
  let F := ∏ x ∈ C, W x
  let D := F.den * ∏ x ∈ S, x
  let Q := (11 : ℕ) ^ e
  let w (x : ℕ) := padicValNat 2 (x + 1)
  obtain ⟨p, hpB, q, hqN, hLink⟩ := core45_two_large_nonseeds_have_binary_link_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN
  obtain ⟨hB, hE⟩ := core45_two_large_nonseeds_force_three_binary_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN
  obtain ⟨r, hrN, y, hyE, hqr, hNPair, hqW, _, _, _, _, _, hOnly, _⟩ :=
    core45_six_large_two_nonseed_links_of_binary_support h hS hm4 he4 hb hCore
      hCount hG hN hpB hqN hLink
  change E.card = 1 at hE
  change y ∈ E at hyE
  change q ≠ r at hqr
  change N = {q, r} at hNPair
  change w q ≤ m / 4 + 5 at hqW
  change ∀ z ∈ G, z ∣ y + 1 → z = r at hOnly
  have hESet : E = {y} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hyE) (by simp [hE])).symm
  obtain ⟨r', hrN', y', hyE', A, hrPos, hyPos, hAPos, hDPos, hDHi, hsPos, hsHi, hrBelow,
    hrLink, hSeed, hw, hBalance⟩ :=
    core45_three_denominator_model_of_mixed_suppliers_at_twenty h hS hm4 he4 hb hCore
      hCount hG hB hN hpB hqN hLink
  change y' ∈ E at hyE'
  have hyEq : y' = y := Finset.mem_singleton.mp (hESet ▸ hyE')
  subst y'
  change r' ∈ N at hrN'
  have hrEq : r' = r := hOnly r' (Finset.mem_filter.mp hrN').1 hrLink
  subst r'
  change 0 < D at hDPos
  change D ≤ 10 ^ 697 at hDHi
  change 0 < s at hsPos
  change 1 + Q = 122 * (y * s) at hSeed
  change w r ≤ m - 383 at hw
  let den := D * 2 ^ (w r + 1)
  change ((A : ℚ) / (den : ℚ)) *
    ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
      (((r : ℚ) + 1) / (r : ℚ))) = 2 at hBalance
  have hScale : 122 * (s * y) = 1 + Q := by rw [Nat.mul_comm s y, ← hSeed]
  have hY : s * y = Y := by
    change s * y = (1 + Q) / 122
    rw [← hScale, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hSmall : (∏ z ∈ S, z) ≤ 10 ^ 503 :=
    (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hsCap : s ≤ 10 ^ 503 := hsHi
  have hrG : r ∈ G := (Finset.mem_filter.mp hrN).1
  obtain ⟨k, hSucc, hCorrection⟩ := core45_eleven_cofactor_correction_at_twenty
    h hS hm4 he4 hb hCore hrG hyE hrLink hOnly hScale hSmall
  have hdenPos : 0 < den := Nat.mul_pos hDPos (Nat.pow_pos Nat.zero_lt_two)
  have hQPos : 0 < Q := Nat.pow_pos (by decide)
  obtain ⟨k', hk'⟩ := (pow_padicValNat_dvd : (2 : ℕ) ^ w r ∣ r + 1)
  have hCross := eleven_three_tail_cross_product_of_balance hdenPos hQPos hyPos hrPos hSeed hBalance
  have hPow := eleven_three_tail_bound_of_factored_den hAPos hQPos hsPos hrBelow hSeed hCross
    (rfl : den = D * 2 ^ (w r + 1)) (hk'.trans (Nat.mul_comm _ _))
  have hmHi : m ≤ 77758 := core45_six_large_at_twenty_binary_bound h hS hm4 he4 hb hCore hCount hG
  change e % 4 = 2 at he4
  have heWide : e ≤ 24190 :=
    eleven_le_24190_of_factored_three_tail he4 (by omega) hDHi hsCap hPow
  have hrCap : w r ≤ 4007 := by
    by_contra! hrHi
    have hrDiv : (2 : ℕ) ^ 4008 ∣ r + 1 :=
      (Nat.pow_dvd_pow 2 (by omega : 4008 ≤ w r)).trans pow_padicValNat_dvd
    exact eleven_cofactor_impossible_of_residue hsPos hsCap hY hSucc hrDiv hCorrection
      (eleven_seed_residue_lt_of_le_24190 heWide he4)
  have heNarrow : e ≤ 2982 := eleven_le_2982_of_factored_three_tail he4 hrCap hDHi hsCap hPow
  have hW := (core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG).1
  change (∑ z ∈ S, w z) ≤ 1528 at hW
  have hTotal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ z ∈ S, w z) + (G.card - N.card) + (∑ z ∈ N, w z) + 379 at hTotal
  rw [hG, hN, hNPair, Finset.sum_pair hqr] at hTotal
  have hmCap : m ≤ 8050 := by omega
  have hmCases := core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore hCount hG hmCap
  obtain ⟨hJ, hrW⟩ := core45_eleven_small_count_and_other_nonseed_weight_at_twenty
    h hS hm4 he4 hb hCore hmCases hCount hG hqr hNPair hqW
  change J.card ≤ 5 at hJ
  change 2450 + 150 * J.card ≤ w r at hrW
  have hsJ : s ≤ 10 ^ (45 * J.card) := calc
    _ ≤ ∏ _z ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _ hz =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    _ = _ := by rw [Finset.prod_const, pow_mul]
  have hrDvd : (2 : ℕ) ^ (2450 + 150 * J.card) ∣ r + 1 :=
    (Nat.pow_dvd_pow 2 hrW).trans pow_padicValNat_dvd
  exact eleven_cofactor_impossible_of_residue hsPos hsJ hY hSucc hrDvd hCorrection
    (eleven_seed_residue_lt_of_le_2982 heNarrow he4 hJ)

#print axioms core45_two_large_nonseeds_impossible_at_twenty

end OMA.Erdos1052Z11ExcludeTwoLargeNonseedsAtTwenty
