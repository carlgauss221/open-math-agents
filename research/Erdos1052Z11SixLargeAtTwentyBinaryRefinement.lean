import Erdos1052Z11SixLargeAtTwentyExponents
import Erdos1052Z11SixLargeElevenSupportAtTwenty
import Erdos1052Z11Core45FiveLargeSeedWeight
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeAtTwentyBinaryRefinement

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents
  (core45_far_six_large_at_twenty_small_product core45_near_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11SixLargeElevenSupportAtTwenty (core45_six_large_eleven_support_at_twenty)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_support_at_twenty)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open OMA.Erdos1052Z11LargePrimeOutsideBoundedPrefix (exists_large_factor_outside_prefix)
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 80000

private theorem binary_anchors_of_three {S B : Finset ℕ} {M L A J : ℕ}
    (hPrime : ∀ p ∈ S ∪ B, p.Prime) (hDisjoint : Disjoint S B) (hB : B.card ≤ 3)
    (hAB : A * J ∣ ∏ p ∈ S ∪ B, p) (hS : (∏ p ∈ S, p) ≤ M) (hL : 0 < L)
    (hA : M * L ^ 2 < A) (hJ : M * L ^ 2 < J) :
    ∃ H ⊆ B, H.card = 2 ∧ ∀ p ∈ H, L < p := by
  have hRest : (S ∪ B) \ S = B := Finset.union_sdiff_cancel_left hDisjoint
  have hSlots : (((S ∪ B) \ S) \ (∅ : Finset ℕ)).card ≤ 2 + 1 := by
    simpa only [hRest, Finset.sdiff_empty] using hB
  obtain ⟨H, hH, hHCard, hBig⟩ := two_anchor_primes (K := 2) hPrime Finset.subset_union_left hAB
    (fun p hp => (Finset.notMem_empty p hp).elim) hSlots hS hL hA hJ
  rw [hRest, Finset.sdiff_empty] at hH
  exact ⟨H, hH, hHCard, hBig⟩

private theorem binary_anchor_of_four {S B : Finset ℕ} {M L X : ℕ}
    (hPrime : ∀ p ∈ S ∪ B, p.Prime) (hDisjoint : Disjoint S B) (hB : B.card ≤ 4)
    (hX : X ∣ ∏ p ∈ S ∪ B, p) (hS : (∏ p ∈ S, p) ≤ M) (hL : 0 < L) (hSize : M * L ^ 4 < X) :
    ∃ p ∈ B, L < p := by
  have hRest : (S ∪ B) \ S = B := Finset.union_sdiff_cancel_left hDisjoint
  have hSlots : ((S ∪ B) \ (S ∪ (∅ : Finset ℕ))).card ≤ 4 := by
    simpa only [Finset.union_empty, hRest] using hB
  have hFiltered : (∏ p ∈ S.filter (fun p => p ∣ X), p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => (hPrime p (Finset.mem_union_left _ hp)).pos)).trans hS
  obtain ⟨p, hp, _, hBig⟩ := exists_large_factor_outside_prefix hPrime Finset.subset_union_left
    hSlots (fun q hq => (Finset.notMem_empty q hq).elim) hX hFiltered hL hSize
  rw [Finset.union_empty, hRest] at hp
  exact ⟨p, hp, hBig⟩

/-- Two large nonbinary exteriors leave three binary slots unless they
exhaust the complement of the binary support. In the latter case a large
eleven-seed factor also makes the eleven power a large denominator. -/
theorem core45_six_large_at_twenty_binary_lt_of_eleven_support
    {n b M scale largeWeight cut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 6 → 1 ≤ E.card → (∏ p ∈ S, p) ≤ M →
    1022 * (10 ^ 194 * M) < scale →
    scale ^ 8 + 1 < 2 ^ (largeWeight + 1) →
    2485 + 3 * largeWeight < cut → 10012 ≤ cut →
    5 * (M * (scale ^ 8) ^ 2) < 2 ^ (2 * (cut / 4)) →
    padicValNat 2 n < cut := by
  intro P T S G E hCount hG hECard hSProd hScale hLightPow hMass hHeavy hBlockPow
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let L := scale ^ 8
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let F := insert (11 ^ e) G
  let D := insert (2 ^ m) F
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change m < cut
  by_contra! hm
  have hLPos : 0 < L := Nat.pow_pos ((Nat.zero_le _).trans_lt hScale)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hBT : B ⊆ T := hBG.trans hGT
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hBig (p : ℕ) (hp : p ∈ G) : (122 : ℕ) < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hBLo : 2 ≤ B.card :=
    (core45_binary_support_at_twenty h hS hm4 he4 hb hCore hCount).2 (show 3 ≤ G.card by omega)
  have hNNonempty : N.Nonempty := (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :
      G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  have hCard : B.card + E.card + N.card = G.card := by
    calc
      _ = ((B ∪ E) ∪ N).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
          Finset.card_union_of_disjoint hBE]
      _ = G.card := congrArg Finset.card hPartition.symm
  have hNHi : N.card ≤ 3 := by omega
  have hBHi : B.card ≤ 4 := by have := hNNonempty.card_pos; omega
  let U_E := S.filter (fun p => p ∣ Y)
  obtain ⟨hUECard, hWeight⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U_E.card ≤ 20 - G.card at hUECard
  change m ≤ 379 + (G.card - N.card) + (U_E.card + 150 * (20 - G.card - U_E.card)) +
    ∑ p ∈ N, w p at hWeight
  have hBudget : m ≤ 2485 + ∑ p ∈ N, w p := by omega
  obtain ⟨r, hr, hMax⟩ := N.exists_max_image w hNNonempty
  have hTotal : (∑ p ∈ N, w p) ≤ 3 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hMax
    _ = N.card * w r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hNHi
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hr
  have hrL : L < r := by
    by_contra! hrSmall
    have hrLight : w r ≤ largeWeight :=
      binary_weight_le_of_bound (Nat.lt_succ_of_le hrSmall) hLightPow
    omega
  have hrHeavy : m / 4 + 6 ≤ w r := by omega
  obtain ⟨q, hqG, hOrder, hDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hr
  have hqL : L < q := by omega
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hqNoBinary : ¬ q ∣ 2 ^ m + 1 :=
    high_weight_nonseed_supplier_not_binary hm4 hmLo (hPrimeG r hrG).pos (hPrimeG q hqG) hDvd hrHeavy
  let R : Finset ℕ := {r, q}
  have hRG : R ⊆ G := Finset.insert_subset hrG (Finset.singleton_subset_iff.mpr hqG)
  have hRCard : R.card = 2 := Finset.card_pair (show r ≠ q by omega)
  have hRBig (p : ℕ) (hp : p ∈ R) : L < p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hrL
    · exact (Finset.mem_singleton.mp hp).symm ▸ hqL
  have hXEq : 5 * X = 2 ^ m + 1 := Nat.mul_div_cancel' (five_dvd_binary_seed hm4)
  have hRNoB : Disjoint R B := Finset.disjoint_left.mpr fun p hpR hpB => by
    have hpRaw := (Finset.mem_filter.mp hpB).2.trans (dvd_mul_left X 5)
    rw [hXEq] at hpRaw
    rcases Finset.mem_insert.mp hpR with rfl | hp
    · exact (Finset.mem_filter.mp hr).2.1 hpRaw
    · exact hqNoBinary ((Finset.mem_singleton.mp hp) ▸ hpRaw)
  have hSB : S ∪ B ⊆ T := Finset.union_subset hST hBT
  have hSBD : Disjoint S B := Finset.disjoint_left.mpr fun p hpS hpB =>
    (Finset.mem_filter.mp (hBG hpB)).2.not_ge (Finset.mem_filter.mp hpS).2
  have hPrimeSB (p : ℕ) (hp : p ∈ S ∪ B) : p.Prime := hPrimeT p (hSB hp)
  have hXDvd : X ∣ ∏ p ∈ S ∪ B, p := by
    have hSupport : T.filter (fun p => p ∣ X) ⊆ S ∪ B := by
      intro p hp
      obtain ⟨hpT, hpX⟩ := Finset.mem_filter.mp hp
      rcases le_or_gt p (10 ^ 45) with hSmall | hLarge
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hSmall⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hLarge⟩, hpX⟩)
    rw [← prime_divisor_filter_product_eq hPrimeT ((dvd_mul_right X Y).trans hXY)]
    exact Finset.prod_dvd_prod_of_subset _ _ id hSupport
  have hTwoNotG : (2 : ℕ) ^ m ∉ G := by
    intro hp
    have hExp := ((Nat.Prime.pow_eq_iff (a := 2) (k := m) (hPrimeG _ hp)).mp rfl).2
    omega
  have hElevenNotG : (11 : ℕ) ^ e ∉ G := by
    intro hp
    have hExp := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) (hPrimeG _ hp)).mp rfl).2
    omega
  have hTwoEleven : (2 : ℕ) ^ m ≠ 11 ^ e := by
    intro hEq
    have hBases := (Nat.Prime.pow_inj' (by decide : Nat.Prime 2) (by decide : Nat.Prime 11)
      (by omega) (by omega) hEq).1
    omega
  have hExtra : ∃ H ⊆ F, H.card = 2 ∧ Disjoint R H ∧ ∀ p ∈ H, L < p := by
    by_cases hThree : B.card ≤ 3
    · obtain ⟨A, J, hBlocks, hA, hJ, _, _⟩ :=
        binary_quotient_two_factor_bounds hm4 (by omega)
      change X = A * J at hBlocks
      have hBlock {d : ℕ} (hd : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * d) : M * L ^ 2 < d := by
        apply Nat.lt_of_mul_lt_mul_left (a := 5)
        exact (hBlockPow.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le hd
      obtain ⟨H, hH, hHCard, hHBig⟩ := binary_anchors_of_three hPrimeSB hSBD hThree
        (hBlocks ▸ hXDvd) hSProd hLPos (hBlock hA) (hBlock hJ)
      exact ⟨H, fun _ hp => Finset.mem_insert_of_mem (hBG (hH hp)), hHCard,
        hRNoB.mono_right hH, hHBig⟩
    have hBR : B ⊆ G \ R :=
      fun p hp => Finset.mem_sdiff.mpr ⟨hBG hp, fun hr => Finset.disjoint_left.mp hRNoB hr hp⟩
    have hRestCard : (G \ R).card = 4 := by
      rw [Finset.card_sdiff_of_subset hRG, hG, hRCard]
    have hRest : G \ R = B := (Finset.eq_of_subset_of_card_le hBR (by omega)).symm
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
    have hyR : y ∈ R := by
      by_contra hyOut
      have hyB : y ∈ B := hRest ▸ Finset.mem_sdiff.mpr ⟨hyG, hyOut⟩
      exact Finset.disjoint_left.mp hBE hyB hy
    have hYPos : 0 < Y := Nat.div_pos
      (show 122 ≤ 1 + (11 : ℕ) ^ e from
        Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega : 2 ≤ e)) 1)
      (by decide)
    have hyUpper : y ≤ 11 ^ e := by
      have hRawPos : 0 < 1 + (11 : ℕ) ^ e := by omega
      have hYRawLt : Y < 1 + 11 ^ e := Nat.div_lt_self hRawPos (by decide)
      have hyLt := (Nat.le_of_dvd hYPos hyY).trans_lt hYRawLt
      omega
    have heBig : L < (11 : ℕ) ^ e := (hRBig y hyR).trans_le hyUpper
    have hMPos : 0 < M := (Finset.prod_pos fun p hp => (hPrimeT p (hST hp)).pos).trans_le hSProd
    have hXSize : M * L ^ 4 < X := by
      apply Nat.lt_of_mul_lt_mul_left (a := 5)
      rw [hXEq]
      calc
        _ = (5 * M) * L ^ 4 := (Nat.mul_assoc _ _ _).symm
        _ ≤ (5 * M) * ((5 * M) * L ^ 4) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hMPos)
        _ = (5 * (M * L ^ 2)) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < ((2 : ℕ) ^ (2 * (cut / 4))) ^ 2 := Nat.pow_lt_pow_left hBlockPow (by decide)
        _ = 2 ^ (2 * (cut / 4) * 2) := (pow_mul 2 (2 * (cut / 4)) 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        _ < _ := Nat.lt_succ_self _
    obtain ⟨z, hzB, hzBig⟩ := binary_anchor_of_four hPrimeSB hSBD hBHi hXDvd hSProd hLPos hXSize
    let H : Finset ℕ := {11 ^ e,z}
    have hzG := hBG hzB
    have hHSub : H ⊆ F := Finset.insert_subset (Finset.mem_insert_self _ _)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hzG))
    have hHCard : H.card = 2 := Finset.card_pair fun heq => hElevenNotG (heq.symm ▸ hzG)
    have hDisj : Disjoint R H := Finset.disjoint_left.mpr fun p hpR hpH => by
      rcases Finset.mem_insert.mp hpH with rfl | hp
      · exact hElevenNotG (hRG hpR)
      · exact Finset.disjoint_left.mp hRNoB hpR ((Finset.mem_singleton.mp hp).symm ▸ hzB)
    refine ⟨H, hHSub, hHCard, hDisj, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact heBig
    · exact (Finset.mem_singleton.mp hp).symm ▸ hzBig
  obtain ⟨H, hHF, hHCard, hRH, hHBig⟩ := hExtra
  obtain ⟨hD, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hD
  have hDCard : D.card = 8 := by omega
  obtain ⟨U, hUD, hUCard, hUSmall, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := 4) (show D.card ≤ 9 by omega)
      (show 4 ≤ D.card by omega) hPos hR ((Nat.mul_le_mul_left 1022 hDen).trans_lt hScale) hBalance
  change ∀ p ∈ U, p < L at hUSmall
  have hTwoBig : L < (2 : ℕ) ^ m :=
    ((Nat.lt_succ_self L).trans hLightPow).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hRHF : R ∪ H ⊆ F := Finset.union_subset (fun _ hp => Finset.mem_insert_of_mem (hRG hp)) hHF
  have hTwoNotF : (2 : ℕ) ^ m ∉ F :=
    fun hp => (Finset.mem_insert.mp hp).elim hTwoEleven hTwoNotG
  let V := insert (2 ^ m) (R ∪ H)
  have hVD : V ⊆ D := Finset.insert_subset (Finset.mem_insert_self _ _)
    (hRHF.trans (Finset.subset_insert _ _))
  have hVCard : V.card = 5 := by
    rw [show V = insert (2 ^ m) (R ∪ H) from rfl,
      Finset.card_insert_of_notMem (fun hp => hTwoNotF (hRHF hp)),
      Finset.card_union_of_disjoint hRH, hRCard, hHCard]
  have hVU : Disjoint V U := Finset.disjoint_left.mpr fun p hpV hpU => by
    have hpBig : L < p :=
      (Finset.mem_insert.mp hpV).elim (fun hEq => hEq.symm ▸ hTwoBig)
        (fun hp => (Finset.mem_union.mp hp).elim (hRBig p) (hHBig p))
    exact hpBig.not_ge (hUSmall p hpU).le
  have hTooMany := Finset.card_le_card (Finset.union_subset hVD hUD)
  rw [Finset.card_union_of_disjoint hVU, hVCard, hUCard, hDCard] at hTooMany
  omega

/-- A far profile with six large exteriors lies in the shorter binary window. -/
theorem core45_far_six_large_at_twenty_binary_refinement {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → padicValNat 2 n ≤ 71206 := by
  intro P T G hCount hG
  have hProd :=
    (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hE := core45_six_large_eleven_support_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hm := core45_six_large_at_twenty_binary_lt_of_eleven_support
    (M := 10 ^ 445) (scale := 1023 * 10 ^ 639) (largeWeight := 17061) (cut := 71208)
    h hS hm4 he4 hb hCore hCount hG hE hProd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  omega

/-- A close profile with six large exteriors also enters the existing binary catalog window. -/
theorem core45_near_six_large_at_twenty_binary_refinement {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → padicValNat 2 n ≤ 77758 := by
  intro P T G hCount hG
  have hProd :=
    (core45_near_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG).2
  have hE := core45_six_large_eleven_support_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hm := core45_six_large_at_twenty_binary_lt_of_eleven_support
    (M := 10 ^ 503) (scale := 1023 * 10 ^ 697) (largeWeight := 18603) (cut := 77760)
    h hS hm4 he4 hb hCore hCount hG hE hProd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  omega

#print axioms core45_six_large_at_twenty_binary_lt_of_eleven_support
#print axioms core45_far_six_large_at_twenty_binary_refinement
#print axioms core45_near_six_large_at_twenty_binary_refinement

end OMA.Erdos1052Z11SixLargeAtTwentyBinaryRefinement
