import Erdos1052Z11TwoElevenTerminalWeightBound
import Erdos1052Z11TwoLargeNonseedElevenBound
import Erdos1052Z11SixLargeSmallSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoLargeNonseedTwoElevenBound

open scoped BigOperators
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11FiveLargeBinarySupport
  (core45_binary_support_at_eighteen prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenWeightBounds (core45_small_eleven_successor_weight_le_350)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11TwoElevenTerminalWeightBound (eleven_two_factor_terminal_weight_sum_le)
open OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers
  (core45_two_large_nonseeds_have_binary_and_eleven_suppliers)
open OMA.Erdos1052Z11TwoLargeNonseedElevenBound (binary_supplier_joint_weight_pow_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private successor_two_eleven_power_le eleven_exponent_le_8214_of_binary_cap
  from Erdos1052Z11TwoLargeNonseedElevenBound

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5000

/-- A uniform upper bound for the eleven exponent when two large exteriors
avoid both seeds and two large exteriors divide the normalized eleven seed. -/
theorem core45_eleven_le_20360_of_two_large_nonseeds_two_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 → E.card = 2 → e ≤ 20360 := by
  intro P T G m e E N hCount hG hN hE
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Q := T.filter (fun p => p ∣ X)
  let QY := T.filter (fun p => p ∣ Y)
  let B := G.filter (fun p => p ∣ X)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  obtain ⟨r, s, p, y, hrs, hNSet, hpB, hyE, _, _, hsBefore, hrDvd, hsDvd, _, _, hmBudget⟩ :=
    core45_two_large_nonseeds_have_binary_and_eleven_suppliers h hS hm4 he4 hb hCore hCount hG hN
  change N = {r, s} at hNSet
  change p ∈ B at hpB
  change y ∈ E at hyE
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  obtain ⟨z, hyz, hESet⟩ : ∃ z, y ≠ z ∧ E = {y, z} := by
    obtain ⟨u, v, huv, hPair⟩ := Finset.card_eq_two.mp hE
    have hMem : y ∈ ({u, v} : Finset ℕ) := hPair ▸ hyE
    rcases Finset.mem_insert.mp hMem with hEq | hMem
    · subst u
      exact ⟨v, huv, hPair⟩
    · have hEq := Finset.mem_singleton.mp hMem
      subst v
      exact ⟨u, huv.symm, hPair.trans (Finset.pair_comm _ _)⟩
  have hzE : z ∈ E := by
    rw [hESet]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨ (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCard : B.card = 2 := by omega
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (q : ℕ) (hq : q ∈ T) : q.Prime := (hP q (Finset.mem_sdiff.mp hq).1).1
  have hPrimeG (q : ℕ) (hq : q ∈ G) : q.Prime := hPrimeT q (Finset.mem_of_mem_filter _ hq)
  have hGSize (q : ℕ) (hq : q ∈ G) : 122 < q :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2
  have hrN : r ∈ N := by rw [hNSet]; exact Finset.mem_insert_self _ _
  have hsN : s ∈ N := by
    rw [hNSet]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hNP : N ⊆ P := by
    exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hrP := hNP hrN
  have hsP := hNP hsN
  have hr11 : r ≠ 11 := fun hEq => (Finset.mem_filter.mp hrP).2 (Finset.mem_singleton.mpr hEq)
  have hs11 : s ≠ 11 := fun hEq => (Finset.mem_filter.mp hsP).2 (Finset.mem_singleton.mpr hEq)
  have hPrimeB (q : ℕ) (hq : q ∈ B) : q.Prime := hPrimeG q (Finset.mem_of_mem_filter _ hq)
  obtain ⟨hSeedDvd, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ q ∈ T, q at hSeedDvd
  change X.Coprime Y at hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hGSum : (∑ q ∈ G, W q) = ((∑ q ∈ B, W q) + (W y + W z)) + (W r + W s) := by
    rw [hPartition, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.sum_union hBE, hESet, hNSet, Finset.sum_pair hyz, Finset.sum_pair hrs]
  have hTSum : (∑ q ∈ T, W q) = (∑ q ∈ S, W q) + ∑ q ∈ G, W q := by
    symm
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ (10 : ℕ) ^ 45) W
  have heEq : e = ∑ q ∈ P, W q := core45_eleven_weight_eq hP hBalance hm4 he4
  rw [← Finset.sum_sdiff (f := W) hCP] at heEq
  change e = (∑ q ∈ T, W q) + ∑ q ∈ C, W q at heEq
  rw [hTSum, hGSum] at heEq
  have hCoreW : (∑ q ∈ C, W q) ≤ 80 := core45_eleven_successor_weight_le hb
  have hSmallW : (∑ q ∈ S, W q) ≤ 350 :=
    core45_small_eleven_successor_weight_le_350 h hS hm4 he4 hb hCore hCount
  let A := W r + ∑ q ∈ B, W q
  let a := W y
  let bW := W z
  let j := W s
  have heBudget : e ≤ 430 + A + (a + bW) + j := by dsimp only [A, a, bW, j]; omega
  have ha : a ≤ e := by dsimp only [a]; omega
  have hbW : bW ≤ e := by dsimp only [bW]; omega
  have hj : j ≤ e := by dsimp only [j]; omega
  have hBQ : B ⊆ Q := fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hq), (Finset.mem_filter.mp hq).2⟩
  have hQProd : (∏ q ∈ Q, q) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hXCap : X ≤ 2 ^ m := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ m := Nat.pow_pos (by decide)
    omega
  have hBProd : (∏ q ∈ B, q) ≤ 2 ^ m := calc
    _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun q hq _ =>
      (hPrimeT q (Finset.mem_of_mem_filter _ hq)).pos
    _ = X := hQProd
    _ ≤ _ := hXCap
  let wR := padicValNat 2 (r + 1)
  let wS := padicValNat 2 (s + 1)
  have hJoint : (2 : ℕ) ^ wR * 11 ^ A ≤ 2 ^ (m + 3) := by
    simpa only [wR, A, W, hBCard, Nat.add_assoc] using
      binary_supplier_joint_weight_pow_le hPrimeB hBProd hpB (hP r hrP).1 hr11 hrDvd
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hwRPos : 0 < (2 : ℕ) ^ wR := Nat.pow_pos (by decide)
  have hACap : A ≤ 8214 := eleven_exponent_le_8214_of_binary_cap hmHi (calc
    _ ≤ (2 : ℕ) ^ wR * 11 ^ A := Nat.le_mul_of_pos_left _ hwRPos
    _ ≤ 2 ^ (m + 3) := hJoint
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega))
  have hBudget : m ≤ 1408 + wR + wS := hmBudget
  have hAUpper : (11 : ℕ) ^ A ≤ 2 ^ (1411 + wS) := by
    apply Nat.le_of_mul_le_mul_left _ hwRPos
    calc
      _ ≤ 2 ^ (m + 3) := hJoint
      _ ≤ 2 ^ (wR + (1411 + wS)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_add _ _ _
  have hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 430 * 2 ^ 1411) * 11 ^ (a + bW) * (s + 1) := calc
    _ ≤ 11 ^ (430 + A + (a + bW) + j) := Nat.pow_le_pow_right (by decide) heBudget
    _ = 11 ^ 430 * 11 ^ A * 11 ^ (a + bW) * 11 ^ j := by rw [pow_add, pow_add, pow_add]
    _ ≤ 11 ^ 430 * 2 ^ (1411 + wS) * 11 ^ (a + bW) * 11 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAUpper))
    _ = (11 ^ 430 * 2 ^ 1411) * 11 ^ (a + bW) * (2 ^ wS * 11 ^ j) := by
      rw [pow_add (2 : ℕ) 1411 wS]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (successor_two_eleven_power_le s)
  have hYProd : (∏ q ∈ QY, q) = Y :=
    prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hSeedDvd)
  have hEQ : QY \ S = E := by
    ext q
    simp only [QY, S, G, E, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hqT, hqY⟩, hqOut⟩
      exact ⟨⟨hqT, lt_of_not_ge (fun hqSmall => hqOut ⟨hqT, hqSmall⟩)⟩, hqY⟩
    · rintro ⟨⟨hqT, hqLarge⟩, hqY⟩
      exact ⟨⟨hqT, hqY⟩, fun hqS => hqLarge.not_ge hqS.2⟩
  have hYFactor : (∏ q ∈ S ∩ QY, q) * (y * z) = Y := calc
    _ = (∏ q ∈ S ∩ QY, q) * ∏ q ∈ E, q := by rw [hESet, Finset.prod_pair hyz]
    _ = _ := by rw [← hEQ, Finset.inter_comm S QY, Finset.prod_inter_mul_prod_sdiff, hYProd]
  let c := 122 * ∏ q ∈ S ∩ QY, q
  have hSPrime (q : ℕ) (hq : q ∈ S) : q.Prime := hPrimeT q (Finset.mem_of_mem_filter _ hq)
  have hc : 1 < c := by
    have hPos : 0 < ∏ q ∈ S ∩ QY, q :=
      Finset.prod_pos fun q hq => (hSPrime q (Finset.mem_inter.mp hq).1).pos
    exact (by decide : 1 < 122).trans_le (Nat.le_mul_of_pos_right _ hPos)
  have hSmallProd : (∏ q ∈ S, q) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hcCap : c ≤ 122 * 10 ^ 361 := by
    apply Nat.mul_le_mul_left
    exact (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_left
      fun q hq _ => (hSPrime q hq).pos).trans hSmallProd
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    apply Nat.mul_div_cancel'
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw : 1 + 11 ^ e = c * y * z := calc
    _ = 122 * Y := hSeed.symm
    _ = 122 * ((∏ q ∈ S ∩ QY, q) * (y * z)) := congrArg (122 * ·) hYFactor.symm
    _ = _ := by dsimp only [c]; ac_rfl
  have hzPos := (hPrimeG z (Finset.mem_of_mem_filter _ hzE)).pos
  have hTerminal := eleven_two_factor_terminal_weight_sum_le hc hcCap hzPos (hP s hsP).1 hs11
    (by omega) hsDvd hRaw ha hbW hj (pow_padicValNat_dvd : (11 : ℕ) ^ a ∣ y + 1)
    (pow_padicValNat_dvd : (11 : ℕ) ^ bW ∣ z + 1)
    (pow_padicValNat_dvd : (11 : ℕ) ^ j ∣ s + 1) hSeed hyY hMagnitude
  rcases le_total 3912 (1536 + e / 2) with hLarge | hSmall
  · rw [max_eq_right hLarge] at hTerminal
    omega
  · rw [max_eq_left hSmall] at hTerminal
    omega

#print axioms core45_eleven_le_20360_of_two_large_nonseeds_two_large_eleven

end OMA.Erdos1052Z11TwoLargeNonseedTwoElevenBound
