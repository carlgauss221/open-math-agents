import Erdos1052Z11FarThreePrefixSupplier
import Erdos1052Z11FarCloseTwoBinaryMiddleWindow
import Erdos1052Z11FarMiddleElevenSingle
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoNonseedPrefixSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarUpperMiddleElevenClose (core45_far_e_ge_3722_of_26530_le)
open OMA.Erdos1052Z11FarEighteenDenominatorModel
  (core45_far_eleven_small_product core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W from Erdos1052Z11Without240283
open private core45_sophie_large_blocks from Erdos1052Z11TwoLargeBinarySophieCofactors
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private two_above_floor_of_three_product from Erdos1052Z11FarThreePrefixSupplier

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 20000

/-- With two large exteriors outside the seeds, one belongs to the short
three-element denominator prefix and the other has a direct eleven supplier. -/
theorem core45_far_two_nonseed_prefix_eleven_supplier {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card = 2 →
      ∃ r ∈ N, ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 ∧ m - 7706 ≤ padicValNat 2 (r + 1) ∧
        ∃ U ⊆ G, U.card = 3 ∧ (∀ p ∈ U, p < 10 ^ 1928) ∧ (∏ p ∈ U, p) ≤ 10 ^ 3374 ∧
          ∃ s ∈ N ∩ U, N = {r, s} ∧ r ∉ U ∧ padicValNat 2 (s + 1) ≤ 6404 := by
  intro P T G m e E N hCount hm hNCard
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let L := (10 : ℕ) ^ 1928
  let H := (2 : ℕ) ^ (m / 2 + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hCounts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCounts
  have hBLo : 3 ≤ B.card :=
    core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hELo : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hCases : (B.card = 4 ∧ E.card = 1) ∨ (B.card = 3 ∧ E.card = 2) := by omega
  have heLo : 3722 ≤ e := core45_far_e_ge_3722_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  obtain ⟨hGPrime, hNext, hNotBinary, hBinaryCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 435) h hS hm4 he4 hb hCore
      (by change 12 * (435 + 6) ≤ m; omega)
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRawB {p : ℕ} (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd hFive)
  have hRawE {p : ℕ} (hp : p ∈ E) : p ∣ 1 + 11 ^ e :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd h122)
  have hBCap (p : ℕ) (hp : p ∈ B) : p ≤ H :=
    hBinaryCap p (Finset.mem_of_mem_filter _ hp) (hRawB hp)

  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have small_product_bound {A : Finset ℕ} (hAK : A ⊆ K) : (∏ p ∈ A, p) ≤ 10 ^ 68 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hAK fun p hp _ =>
      (hPrimeT p (hST (Finset.mem_of_mem_filter _ hp))).pos).trans hKProd
  let Q := T.filter (fun p => p ∣ X)
  have hBQCap : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 68 := by
    apply small_product_bound
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inl ((Finset.mem_filter.mp hpQ).2.trans
      (Nat.div_dvd_of_dvd hFive))⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hBinaryFactor⟩ := core45_sophie_large_blocks
    h hS hm4 he4 hb hCore (M := 10 ^ 284) (Nat.pow_le_pow_right (by decide) (by decide))
      (core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount)
  change 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p at hBinaryFactor
  have binary_product_gt {A : ℕ} (hA : 5 * 10 ^ 68 * A < (2 : ℕ) ^ (2 * (m / 4))) :
      H * A < ∏ p ∈ B, p := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5 * 10 ^ 68)
    calc
      _ = (5 * 10 ^ 68 * A) * H := by ac_rfl
      _ < 2 ^ (2 * (m / 4)) * H := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos Nat.zero_lt_two)
      _ = 2 ^ m := by dsimp only [H]; rw [← pow_add, show 2 * (m / 4) + (m / 2 + 1) = m by omega]
      _ < 2 ^ m + 1 := Nat.lt_succ_self _
      _ = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p := hBinaryFactor
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hBQCap)
  have hBinaryGT : H * L ^ 2 < ∏ p ∈ B, p := binary_product_gt (calc
    _ < (2 : ℕ) ^ 13264 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega))
  have hBinaryGT' : H * 10 ^ 3374 < ∏ p ∈ B, p :=
    (Nat.mul_le_mul_left H (by decide +kernel : (10 : ℕ) ^ 3374 ≤ L ^ 2)).trans_lt hBinaryGT
  let J := S.filter (fun p => p ∣ Y)
  have hJCap : (∏ p ∈ J, p) ≤ 10 ^ 68 := by
    apply small_product_bound
    intro p hp
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inr (hpY.trans (Nat.div_dvd_of_dvd h122))⟩
  have hYProd : (∏ p ∈ T.filter (fun p => p ∣ Y), p) = Y :=
    prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hXY)
  have hYSupport : T.filter (fun p => p ∣ Y) = J ∪ E := by
    ext p
    simp only [J, E, S, G, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpT, hpY⟩
      exact (le_or_gt p (10 ^ 45)).elim (fun hs => Or.inl ⟨⟨hpT, hs⟩, hpY⟩)
        (fun hg => Or.inr ⟨⟨hpT, hg⟩, hpY⟩)
    · rintro (⟨⟨hpT, _⟩, hpY⟩ | ⟨⟨hpT, _⟩, hpY⟩) <;> exact ⟨hpT, hpY⟩
  have hJE : Disjoint J E := Finset.disjoint_left.mpr fun _ hpJ hpE =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpJ).1).2
  rw [hYSupport, Finset.prod_union hJE] at hYProd
  have hElevenFactor : 1 + 11 ^ e = 122 * (∏ p ∈ J, p) * ∏ p ∈ E, p := by
    rw [Nat.mul_assoc, hYProd]
    exact (Nat.mul_div_cancel' h122).symm
  have hElevenGT : 10 ^ 3374 < ∏ p ∈ E, p := by
    by_contra! hUpper
    have hLower : 122 * 10 ^ 68 * 10 ^ 3374 < (11 : ℕ) ^ e :=
      (by decide +kernel : (122 : ℕ) * 10 ^ 68 * 10 ^ 3374 < 11 ^ 3722).trans_le
        (Nat.pow_le_pow_right (by decide) heLo)
    exact hLower.not_ge (calc
      _ ≤ 1 + 11 ^ e := Nat.le_add_left _ 1
      _ = _ := hElevenFactor
      _ ≤ 122 * 10 ^ 68 * 10 ^ 3374 := Nat.mul_le_mul (Nat.mul_le_mul_left 122 hJCap) hUpper)

  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let R := ∏ p ∈ C ∪ S, W p
  have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧ R.den ≤ 10 ^ 478 ∧
    R * (∏ p ∈ D, W p) = 2 at hModel
  obtain ⟨hDCard, hDPos, hR, hRDen, hRBalance⟩ := hModel
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
    (k := 3) hDCard.le (by omega) hDPos hR hRDen hRBalance
  change ∀ p ∈ U, p < L at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
  have hLBits : L + 1 < (2 : ℕ) ^ 6405 := by decide +kernel
  have hmPower : L < (2 : ℕ) ^ m := (Nat.lt_of_succ_lt hLBits).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hePower : L < (11 : ℕ) ^ e := (by decide +kernel : L < 11 ^ 3722).trans_le
    (Nat.pow_le_pow_right (by decide) heLo)
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
    · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmPower.le))
    rcases Finset.mem_insert.mp hpD with hpE | hpG
    · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ hePower.le))
    · exact hpG
  have hNInside : (N ∩ U).Nonempty := by
    by_contra hNone
    have hUBE : U ⊆ B ∪ E := by
      intro p hpU
      have hpG := hUG hpU
      rw [hPart] at hpG
      exact (Finset.mem_union.mp hpG).resolve_right fun hpN =>
        hNone ⟨p, Finset.mem_inter.mpr ⟨hpN, hpU⟩⟩
    rcases hCases with ⟨hB, hE⟩ | ⟨hB, hE⟩
    · obtain ⟨y, hEY⟩ := Finset.card_eq_one.mp hE
      have hyBig : L < y := by
        have hy := hElevenGT
        rw [hEY, Finset.prod_singleton] at hy
        exact (Nat.pow_le_pow_right (by decide) (by decide : 1928 ≤ 3374)).trans_lt hy
      have hUB : U ⊆ B := fun p hp => (Finset.mem_union.mp (hUBE hp)).resolve_right fun hpE => by
        rw [hEY, Finset.mem_singleton] at hpE
        exact (hUCut p hp).not_ge (hpE.symm ▸ hyBig.le)
      have hExtra : (B \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hUB, hB, hUCard]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hExtra
      have hxB : x ∈ B := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      exact hBinaryGT'.not_ge (calc
        _ = (∏ p ∈ B \ U, p) * ∏ p ∈ U, p := (Finset.prod_sdiff hUB).symm
        _ = x * ∏ p ∈ U, p := by rw [hx, Finset.prod_singleton]
        _ ≤ H * 10 ^ 3374 := Nat.mul_le_mul (hBCap x hxB) hUProd)
    · obtain ⟨a, haB, c, hcB, hac, haBig, hcBig⟩ :=
        two_above_floor_of_three_product hB hBCap hBinaryGT
      let V : Finset ℕ := {a, c}
      have hVB : V ⊆ B := Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hcB)
      have hVCard : V.card = 2 := Finset.card_pair hac
      have hVOut (p : ℕ) (hp : p ∈ U) : p ∉ V := by
        simp only [V, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hpEq => (hUCut p hp).not_ge (hpEq.symm ▸ haBig.le),
          fun hpEq => (hUCut p hp).not_ge (hpEq.symm ▸ hcBig.le)⟩
      have hUSub : U ⊆ (B \ V) ∪ E := fun p hp =>
        (Finset.mem_union.mp (hUBE hp)).elim
          (fun hpB => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpB, hVOut p hp⟩))
          (Finset.mem_union_right _)
      have hComp : Disjoint (B \ V) E := hBE.mono_left Finset.sdiff_subset
      have hCompCard : ((B \ V) ∪ E).card = 3 := by
        rw [Finset.card_union_of_disjoint hComp, Finset.card_sdiff_of_subset hVB, hB, hVCard, hE]
      have hUEq : U = (B \ V) ∪ E := Finset.eq_of_subset_of_card_le hUSub (by omega)
      have hEU : E ⊆ U := fun p hp => hUEq ▸ Finset.mem_union_right _ hp
      exact hElevenGT.not_ge ((Finset.prod_le_prod_of_subset_of_one_le' hEU
        (fun p hp _ => (hPrimeG p (hUG hp)).pos)).trans hUProd)

  have hSeedWeight (p : ℕ) (hp : p ∈ B ∪ E) : w p = 1 := by
    rcases Finset.mem_union.mp hp with hpB | hpE
    · obtain ⟨hpPrime, hpTwo⟩ := hGPrime p (Finset.mem_of_mem_filter _ hpB)
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega) (hRawB hpB)
    · obtain ⟨hpPrime, hpTwo⟩ := hGPrime p (Finset.mem_of_mem_filter _ hpE)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hRawE hpE)
  have hSeedSum : (∑ p ∈ B ∪ E, w p) = 5 := calc
    _ = ∑ _p ∈ B ∪ E, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (B ∪ E).card := by simp
    _ = 5 := by rw [Finset.card_union_of_disjoint hBE]; omega
  have hTail : T \ S = G := by
    ext p
    simp only [G, S, Finset.mem_sdiff, Finset.mem_filter, ← not_le]
    tauto
  have hSplit : (∑ p ∈ G, w p) + ∑ p ∈ S, w p = ∑ p ∈ T, w p := by
    rw [← hTail]
    exact Finset.sum_sdiff hST
  have hGSum : (∑ p ∈ G, w p) = 5 + ∑ p ∈ N, w p := by
    rw [hPart, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩), hSeedSum]
  have hmEq : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hBudget : m ≤ 1302 + ∑ p ∈ N, w p := by omega
  obtain ⟨r, hrN, hrMax⟩ := N.exists_max_image w (Finset.card_pos.mp (by omega))
  have hSumMax : (∑ p ∈ N, w p) ≤ 2 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hrMax
    _ = 2 * w r := by simp [hNCard]
  have hrLarge : L < r := by
    apply Nat.lt_of_succ_lt_succ
    exact hLBits.trans_le (Nat.le_of_dvd (Nat.succ_pos r)
      ((pow_dvd_pow 2 (show 6405 ≤ w r by omega)).trans pow_padicValNat_dvd))
  have hrOut : r ∉ U := fun hrU => (hUCut r hrU).not_ge hrLarge.le
  obtain ⟨s, hs⟩ := hNInside
  obtain ⟨hsN, hsU⟩ := Finset.mem_inter.mp hs
  have hrs : r ≠ s := fun hEq => hrOut (hEq.symm ▸ hsU)
  have hNPair : N = {r, s} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hsN))
      (by rw [hNCard, Finset.card_pair hrs])).symm
  rw [hNPair, Finset.sum_pair hrs] at hBudget
  have hsWeight : w s ≤ 6404 := by
    by_contra! hLarge
    have hLower := Nat.le_of_dvd (Nat.succ_pos s)
      ((pow_dvd_pow 2 (show 6405 ≤ w s by omega)).trans pow_padicValNat_dvd)
    exact (hLBits.trans_le hLower).not_ge (Nat.succ_le_succ (hUCut s hsU).le)
  have hrWeight : m - 7706 ≤ w r := by omega
  obtain ⟨y, hyG, hrBefore, hrSupplier⟩ := hNext r hrN
  have hyN : y ∉ N := by
    rw [hNPair]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, fun hEq => (hUCut s hsU).not_ge (hEq ▸ (by omega : L ≤ y))⟩
  have hySeed : y ∈ B ∪ E := (Finset.mem_union.mp (hPart ▸ hyG)).resolve_right hyN
  have hyE : y ∈ E := (Finset.mem_union.mp hySeed).resolve_left fun hyB =>
    (hNotBinary r hrN (by omega : m / 3 - 435 ≤ w r) y hyG hrSupplier) (hRawB hyB)
  exact ⟨r, hrN, y, hyE, hrBefore, hrSupplier, hrWeight,
    U, hUG, hUCard, hUCut, hUProd, s, hs, hNPair, hrOut, hsWeight⟩

#print axioms core45_far_two_nonseed_prefix_eleven_supplier

end OMA.Erdos1052Z11FarTwoNonseedPrefixSupplier
