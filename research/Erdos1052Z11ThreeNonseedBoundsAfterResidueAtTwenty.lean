import Erdos1052Z11ThreeNonseedsBothBinarySuppliersAtTwenty
import Erdos1052Z11TwoBinaryLinksElevenBoundsAtTwenty
import Erdos1052Z11ElevenSuccessorOfTwoBinaryLinks
import Erdos1052Z11DisjointElevenCofactorAtTwenty
import Erdos1052Z11ElevenCofactorResidueBounds
import Erdos1052Z11ElevenUpper2982AtTwenty
import Erdos1052Z11SeedFreePrefixThrough11850
import Erdos1052Z11SmallSeedWeightsOfExteriorPrefix
import Erdos1052Z11TwoSmallBinarySeedFactors
import Erdos1052Z11SixLargeBinaryCap8050
import Erdos1052Z11ElevenUpper2210AtTwenty
import Erdos1052Z11NearNineBinaryFreePrefixWithTenth
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeNonseedBoundsAfterResidueAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeNonseedsBothBinarySuppliersAtTwenty
  (core45_three_nonseeds_distinct_binary_links_at_twenty)
open OMA.Erdos1052Z11TwoBinaryLinksElevenBoundsAtTwenty
  (core45_three_denominator_model_of_two_binary_links_at_twenty)
open OMA.Erdos1052Z11ElevenSuccessorOfTwoBinaryLinks
  (core45_eleven_successor_unique_large_divisor_of_two_binary_links)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds
  (core45_six_large_at_twenty_binary_bound core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_six_large_small_binary_weight_bounds core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11DisjointElevenCofactorAtTwenty (core45_eleven_cofactor_correction_at_twenty)
open OMA.Erdos1052Z11ElevenCofactorResidueBounds
  (eleven_seed_residue_lt_of_le_24190 eleven_seed_residue_lt_of_le_2982 eleven_cofactor_impossible_of_residue)
open OMA.Erdos1052Z11SeedFreePrefixThrough11850 (core45_seed_free_prefix_through_11850_at_twenty)
open OMA.Erdos1052Z11SmallSeedWeightsOfExteriorPrefix (core45_small_seed_weights_of_exterior_prefix_at_twenty)
open OMA.Erdos1052Z11TwoSmallBinarySeedFactors (core45_two_small_binary_seed_factors_at_three_exponents)
open OMA.Erdos1052Z11SixLargeBinaryCap8050 (core45_binary_cases_of_le_8050_at_twenty)
open OMA.Erdos1052Z11SingleElevenThreeTailBound
  (eleven_three_tail_cross_product_of_balance eleven_three_tail_bound_of_factored_den)
open OMA.Erdos1052Z11N3ThreeTailConstants
  (eleven_le_24190_of_factored_three_tail eleven_le_2982_of_factored_three_tail
    eleven_le_2210_of_factored_three_tail)
open OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth (core45_near_nine_binary_free_prefix_with_tenth)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open private W from Erdos1052Z11Without240283
open private core45_den_le from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 17000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 4100

/-- The three large nonseeds force two binary exponent cases. The binary
residue window and the seed-free prefix provide independent upper and
lower bounds for the eleven recipient's binary successor valuation. -/
theorem core45_three_nonseed_bounds_after_residue_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun z => 10 ^ 45 < z)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun z => ¬ z ∣ 2 ^ m + 1 ∧ ¬ z ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      (m = 5314 ∨ m = 5318) ∧ e ≤ 2210 := by
  intro P T G m e N hCount hG hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun z => z ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun z => z ∣ X)
  let E := G.filter (fun z => z ∣ Y)
  let J := S.filter (fun z => z ∣ Y)
  let s := ∏ z ∈ J, z
  let F := ∏ z ∈ C, W z
  let D := F.den * ∏ z ∈ S, z
  let Q := (11 : ℕ) ^ e
  let w (z : ℕ) := padicValNat 2 (z + 1)
  obtain ⟨p, t, a, c, hpt, hBPair, hac, haN, hcN, haLink, hcLink⟩ :=
    core45_three_nonseeds_distinct_binary_links_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  let U := ({a, c} : Finset ℕ)
  change B = {p, t} at hBPair
  change a ∈ N at haN
  change c ∈ N at hcN
  have hpB : p ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have htB : t ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hUN : U ⊆ N := Finset.insert_subset haN (Finset.singleton_subset_iff.mpr hcN)
  have hU : U.card = 2 := Finset.card_pair hac
  have hLinks : ∀ x ∈ U, ∃ z ∈ B, x ∣ z + 1 := by
    intro z hz
    change z ∈ ({a, c} : Finset ℕ) at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨p, hpB, haLink⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      exact ⟨t, htB, hcLink⟩
  obtain ⟨r, hrNU, y, hyE, A, hrPos, hyPos, hAPos, hDPos, hsPos, hsHi, hrBelow,
    hrLink, hSeed, hw, hBalance⟩ :=
    core45_three_denominator_model_of_two_binary_links_at_twenty h hS hm4 he4 hb hCore
      hCount hG hN hUN hU hLinks
  change r ∈ N \ U at hrNU
  change y ∈ E at hyE
  change 0 < D at hDPos
  change 0 < s at hsPos
  change s ≤ ∏ z ∈ S, z at hsHi
  change 1 + Q = 122 * (y * s) at hSeed
  change w r ≤ m - 382 at hw
  let den := D * 2 ^ (w r + 1)
  change ((A : ℚ) / (den : ℚ)) *
    ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
      (((r : ℚ) + 1) / (r : ℚ))) = 2 at hBalance
  have hOnly := core45_eleven_successor_unique_large_divisor_of_two_binary_links
    (U := U) h hS hm4 he4 hb hCore hN hUN hU hLinks hrNU hyE
  have hrN := (Finset.mem_sdiff.mp hrNU).1
  have hrG : r ∈ G := (Finset.mem_filter.mp hrN).1
  have hScale : 122 * (s * y) = 1 + Q := by rw [Nat.mul_comm s y, ← hSeed]
  have hY : s * y = Y := by
    change s * y = (1 + Q) / 122
    rw [← hScale, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hSmall : (∏ z ∈ S, z) ≤ 10 ^ 503 :=
    (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hsCap := hsHi.trans hSmall
  have hDHi : D ≤ 10 ^ 697 := calc
    _ ≤ 10 ^ 194 * 10 ^ 503 := Nat.mul_le_mul (core45_den_le b hb) hSmall
    _ = _ := (pow_add (10 : ℕ) 194 503).symm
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
  have heNarrow := eleven_le_2982_of_factored_three_tail he4 hrCap hDHi hsCap hPow

  have hPrimeG (z : ℕ) (hz : z ∈ G) : z.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1))
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  change m % 4 = 2 at hm4
  have hBinaryWeight (z x : ℕ) (hz : z ∈ B) (hx : x ∈ N) (hxLink : x ∣ z + 1) :
      w x ≤ m / 4 + 5 := by
    by_contra! hToo
    change m / 4 + 5 < padicValNat 2 (x + 1) at hToo
    have hzRaw : z ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hz).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
      (hPrimeG x (Finset.mem_filter.mp hx).1).pos
      (hPrimeG z (Finset.mem_filter.mp hz).1) hxLink (by omega) hzRaw
  have haCap := hBinaryWeight p a hpB haN haLink
  have hcCap := hBinaryWeight t c htB hcN hcLink
  have hrOut := (Finset.mem_sdiff.mp hrNU).2
  have hNSet : N = insert r U := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hrN hUN)
    rw [Finset.card_insert_of_notMem hrOut, hN, hU]
  have hTotal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ z ∈ S, w z) + (G.card - N.card) + (∑ z ∈ N, w z) + 379 at hTotal
  rw [hG, hN, hNSet, Finset.sum_insert hrOut] at hTotal
  change m = (∑ z ∈ S, w z) + (6 - 3) + (w r + ∑ z ∈ ({a, c} : Finset ℕ), w z) + 379 at hTotal
  rw [Finset.sum_pair hac] at hTotal
  have hW := (core45_six_large_small_binary_weight_bounds
    h hS hm4 he4 hb hCore hCount hG).1
  change (∑ z ∈ S, w z) ≤ 1528 at hW
  have hmBound : m ≤ 11850 := by omega
  obtain ⟨V, hVS, hVK, hVNear, hVFar⟩ := core45_seed_free_prefix_through_11850_at_twenty
    h hS hm4 he4 hb hCore hCount hG hmBound
  let L := S.filter (fun z => z ∣ X)
  obtain ⟨hCounts, hWeighted⟩ := core45_small_seed_weights_of_exterior_prefix_at_twenty
    (U := V) h hS hm4 he4 hb hCore hCount hG hVS hVK hVNear hVFar
  change L.card + J.card ≤ 5 at hCounts
  change (∑ z ∈ S, w z) + 149 * (L.card + J.card) ≤ 1077 at hWeighted
  have hJ : J.card ≤ 5 := by omega
  have hsJ : s ≤ 10 ^ (45 * J.card) := calc
    _ ≤ ∏ _z ∈ J, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _ hz =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    _ = _ := by rw [Finset.prod_const, pow_mul]
  have hrSmall : w r < 2450 + 150 * J.card := by
    by_contra! hrBig
    have hrDvd : (2 : ℕ) ^ (2450 + 150 * J.card) ∣ r + 1 :=
      (Nat.pow_dvd_pow 2 hrBig).trans pow_padicValNat_dvd
    exact eleven_cofactor_impossible_of_residue hsPos hsJ hY hSucc hrDvd hCorrection
      (eleven_seed_residue_lt_of_le_2982 heNarrow he4 hJ)
  have hm8050 : m ≤ 8050 := by omega
  have hmCases : m = 5314 ∨ m = 5318 ∨ m = 7522 :=
    core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore hCount hG hm8050
  have hB : B.card = 2 := by rw [hBPair, Finset.card_pair hpt]
  have hL : 2 ≤ L.card := core45_two_small_binary_seed_factors_at_three_exponents
    h hS hm4 he4 hb hCore hmCases hB
  have hmExact : m = 5314 ∨ m = 5318 := by omega
  have hJCard : J.card ≤ 3 := by omega
  have hrTight : w r ≤ 2899 := by omega
  have hsTight : s ≤ 10 ^ 135 := hsJ.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hSTight : (∏ z ∈ S, z) ≤ 10 ^ 452 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      obtain ⟨_, _, _, _, _, z, _, hzHi, hCap⟩ :=
        core45_near_nine_binary_free_prefix_with_tenth h hS hm4 he4 hb hCore hc hcD hmExact hCount hG
      exact hCap.trans ((Nat.mul_le_mul_right (10 ^ 414) hzHi).trans (by decide +kernel))
    · have hCap := (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore
        (fun c hc hcD => hClose ⟨c, hc, hcD⟩) hCount hG).2
      exact hCap.trans (by decide +kernel)
  have hDTight : D ≤ 10 ^ 646 := calc
    _ ≤ 10 ^ 194 * 10 ^ 452 := Nat.mul_le_mul (core45_den_le b hb) hSTight
    _ = _ := (pow_add (10 : ℕ) 194 452).symm
  exact ⟨hmExact, eleven_le_2210_of_factored_three_tail he4 hrTight hDTight hsTight hPow⟩

#print axioms core45_three_nonseed_bounds_after_residue_at_twenty

end OMA.Erdos1052Z11ThreeNonseedBoundsAfterResidueAtTwenty
