import Erdos1052Z11NineOppositePairLowCut
import Erdos1052Z11NineFourTwoThreeTerminalElevenEdgeData
import Erdos1052Z11SophieBinaryChainWeight
import Erdos1052Z11NineBinaryChainEarlyBudget
import Erdos1052Z11NineBinaryChainGaps
import Erdos1052Z11NineBinaryChainNoCongruence

namespace OMA.Erdos1052Z11NineBinaryChainClose

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineFourTwoThreeTerminalElevenEdgeData
  (core45_nine_four_two_three_terminal_eleven_edge_data)
open OMA.Erdos1052Z11SophieBinaryChainWeight (sophie_binary_chain_weight_product_le)
open OMA.Erdos1052Z11NineTwoElevenDirectIdleHigh
  (ordinary_cofactor_odd_of_exact_binary_weight two_eleven_direct_idle_high_impossible)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineFourUniqueSupplierShortCut (core45_nine_four_unique_supplier_m_lt_8314)
open OMA.Erdos1052Z11NineBinaryChainEarlyBudget (core45_nine_unique_binary_early_companion_and_budget)
open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_asym_arithmetic)
open OMA.Erdos1052Z11NineBinaryChainGaps (nine_binary_chain_upper_gap_1549 nine_binary_chain_upper_gap_1789)
open OMA.Erdos1052Z11NineBinaryChainNoCongruence
  (nine_binary_chain_no_congruence_330 nine_binary_chain_no_congruence_435)
open OMA.Erdos1052Z11NineOppositePairLowCut (core45_nine_four_two_three_direct_binary_low_cut)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 18000

/-- The third successor edge cannot be the second step of a chain
starting from the binary supplier. -/
theorem core45_nine_binary_chain_impossible {n b x y z r s t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → x ∈ B →
    E = {y, z} → y ≠ z → N = {r, s, t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = s then {t} else ∅)) →
      False := by
  intro P T G m e B E N C hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges
  let u := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hm : m = 2 * u := by dsimp only [u]; omega
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨cf, hPositive, hJoint, hShape, hwBinary, _, _, hrPos, hyShape, hzShape, hrShape,
      hRaw, hje, hke, heHi, hmBudget, hwBudget⟩ :=
    core45_nine_four_two_three_terminal_eleven_edge_data h hS hm4 he4 hb hCore hCount hNine
      hxB (Or.inr rfl) hESet hyz hNSet hrs hrt hst hEdges
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  change ∀ p ∈ B, w p = 1 at hwBinary
  change m ≤ 1258 + w r + w s + w t at hmBudget
  change w r + 385 ≤ m at hwBudget
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hxG := hBG hxB
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htN : t ∈ N := hNSet.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hyG := hEG hyE
  have hzG := hEG hzE
  have hrG := hNG hrN
  have hsG := hNG hsN
  have htG := hNG htN
  have hBig (p : ℕ) (hp : p ∈ G) : 10 ^ 45 < p := (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp))))
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hNeBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun hEq => Finset.disjoint_left.mp hBE hp (hEq.symm ▸ hq)
  have hNeBN {p q : ℕ} (hp : p ∈ B) (hq : q ∈ N) : p ≠ q :=
    fun hEq => Finset.disjoint_left.mp hBN hp (hEq.symm ▸ hq)
  have hNeEN {p q : ℕ} (hp : p ∈ E) (hq : q ∈ N) : p ≠ q :=
    fun hEq => Finset.disjoint_left.mp hEN hp (hEq.symm ▸ hq)
  have hCx : C x = {s} := by
    rw [hEdges x hxG, if_pos rfl, if_neg (hNeBE hxB hyE), if_neg (hNeBN hxB hsN),
      Finset.union_empty, Finset.union_empty]
  have hCs : C s = {t} := by
    rw [hEdges s hsG, if_neg (hNeBN hxB hsN).symm, if_neg (hNeEN hyE hsN).symm,
      if_pos rfl, Finset.empty_union, Finset.empty_union]
  have hXLink : 2 * s ≤ x + 1 := by
    have hDvd : 2 * s ∣ x + 1 := ⟨11 ^ j x * cf x, by
      rw [hShape x hxG, hwBinary x hxB, hCx, Finset.prod_singleton, pow_one]
      ring⟩
    exact Nat.le_of_dvd (Nat.succ_pos x) hDvd
  have hSLink : 2 ^ w s * t ≤ s + 1 := by
    have hDvd : (2 : ℕ) ^ w s * t ∣ s + 1 := ⟨11 ^ j s * cf s, by
      rw [hShape s hsG, hCs, Finset.prod_singleton]
      ring⟩
    exact Nat.le_of_dvd (Nat.succ_pos s) hDvd
  have hTLink : 2 ^ w t ≤ t + 1 :=
    Nat.le_of_dvd (Nat.succ_pos t)
      ((Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero t)).mpr le_rfl)
  have hxMin : 9 ≤ x := (by decide : (9 : ℕ) ≤ 10 ^ 45).trans (hBig x hxG).le
  have htMin : 3 ≤ t := (by decide : (3 : ℕ) ≤ 10 ^ 45).trans (hBig t htG).le
  obtain ⟨_, hUnion, _, _⟩ := core45_nine_early_sophie_block_products
    h hS hm4 he4 hb hCore hCount hNine (show 2503 ≤ u by omega)
  change (Q true).primeFactors ∪ (Q false).primeFactors = B at hUnion
  obtain ⟨initialSign, hxFactor⟩ : ∃ sign, x ∈ (Q sign).primeFactors := by
    rcases Finset.mem_union.mp (hUnion.symm ▸ hxB) with hxPlus | hxMinus
    · exact ⟨true, hxPlus⟩
    · exact ⟨false, hxMinus⟩
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd (show 2503 ≤ u by omega)
  have hQPos (sign : Bool) : 0 < Q sign := by
    cases sign
    · exact Nat.zero_lt_of_lt hMinus
    · exact Nat.zero_lt_of_lt hPlus
  obtain ⟨c, hc, hRawSign⟩ := raw_sophie_block_scale huOdd initialSign
  have hcPos : 0 < c := by rcases hc with rfl | rfl <;> decide
  have hxRaw : x ≤ (if initialSign then sophiePlus u else sophieMinus u) := calc
    _ ≤ Q initialSign := Nat.le_of_dvd (hQPos initialSign) (Nat.mem_primeFactors.mp hxFactor).2.1
    _ ≤ c * Q initialSign := Nat.le_mul_of_pos_left _ hcPos
    _ = _ := hRawSign.symm
  have hWeightSum : w s + w t ≤ u := by
    have hWeight := sophie_binary_chain_weight_product_le (c := 1)
      (show 9 ≤ u by omega) initialSign hxMin htMin (by simpa only [mul_one] using hxRaw)
      hXLink hSLink hTLink
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      (by simpa only [mul_one] using hWeight)
  have hShortEnough : m < 16970 := by
    by_contra! hmLarge
    have hwLo : 7226 ≤ w r := by omega
    have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
    change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
    rw [if_pos hNine] at hmHi
    have hwHi : w r ≤ 213670 := by omega
    have hyr := hNeEN hyE hrN
    have hzr := hNeEN hzE hrN
    have hSub : ({y, z, r} : Finset ℕ) ⊆ G :=
      Finset.insert_subset hyG (Finset.insert_subset hzG (Finset.singleton_subset_iff.mpr hrG))
    have hCap : cf y * cf z * cf r ≤ 10 ^ 508 := calc
      _ = ∏ p ∈ ({y, z, r} : Finset ℕ), cf p := by
        rw [Finset.prod_insert (show y ∉ ({z, r} : Finset ℕ) by simp [hyz, hyr]),
          Finset.prod_pair hzr, Nat.mul_assoc]
      _ ≤ ∏ p ∈ G, cf p := Finset.prod_le_prod_of_subset_of_one_le' hSub
        (fun p hp _ => Nat.succ_le_of_lt (hPositive p hp))
      _ ≤ _ := hJoint
    have hOdd (p : ℕ) (hp : p ∈ G) : Odd (cf p) := by
      apply ordinary_cofactor_odd_of_exact_binary_weight (u := p + 1)
        (v := 11 ^ j p * ∏ q ∈ C p, q) (Nat.succ_ne_zero p)
      change p + 1 = 2 ^ w p * (11 ^ j p * ∏ q ∈ C p, q) * cf p
      rw [hShape p hp]
      ring
    have hProductOdd : Odd (cf y * cf z * cf r) := ((hOdd y hyG).mul (hOdd z hzG)).mul (hOdd r hrG)
    have hCapLt : cf y * cf z * cf r < 10 ^ 508 := lt_of_le_of_ne hCap
      (fun heq => (by decide +kernel : ¬ Odd ((10 : ℕ) ^ 508)) (heq ▸ hProductOdd))
    have hCapTight : cf y * cf z * cf r ≤ 10 ^ 508 - 1 := by omega
    exact two_eleven_direct_idle_high_impossible hrPos
      (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hCapTight hwLo hwHi heHi he4
      hje hke rfl hRaw hyShape hzShape hrShape
  have hOther (p : ℕ) (hpB : p ∈ B) (hpx : p ≠ x) : C p = ∅ := by
    simpa only [if_neg hpx, if_neg (hNeBE hpB hyE), if_neg (hNeBN hpB hsN),
      Finset.empty_union] using hEdges p (hBG hpB)
  have hmShort := core45_nine_four_unique_supplier_m_lt_8314
    h hS hm4 he4 hb hCore hCount hNine hFourB (hShortEnough.trans (by decide)) hxB hOther
  obtain ⟨_, huHi, huRange, sign, q, hqLarge, hxCompanion, hEarlyCap⟩ :=
    core45_nine_unique_binary_early_companion_and_budget (cf := cf)
      h hS hm4 he4 hb hCore hCount hNine hFourB hmShort hxB hyE hzE hyz hrN hOther
      hPositive hJoint hwBinary hShape
  change u ≤ 4153 at huHi
  change u ≤ 2699 ∨ 2897 ≤ u at huRange
  have hWeightQ := sophie_binary_chain_weight_product_le (show 9 ≤ u by omega) sign
    hxMin htMin hxCompanion hXLink hSLink hTLink
  have hq : (2 : ℕ) ^ 149 < q :=
    (by decide +kernel : (2 : ℕ) ^ 149 ≤ 10 ^ 45).trans_lt hqLarge
  have hStrictWeight : (2 : ℕ) ^ (w s + w t + 149) < 2 ^ u := calc
    _ = 2 ^ (w s + w t) * 2 ^ 149 := by rw [pow_add]
    _ < 2 ^ (w s + w t) * q := Nat.mul_lt_mul_of_pos_left hq (Nat.pow_pos (by decide))
    _ ≤ _ := hWeightQ
  have hSum : w s + w t + 150 ≤ u := Nat.succ_le_of_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hStrictWeight)
  change cf y * cf z * cf r ≤ 2 ^ (if u ≤ 2699 then 375 else 253) at hEarlyCap
  by_cases huEarly : u ≤ 2699
  · rw [if_pos huEarly] at hEarlyCap
    have hwLo : 1549 ≤ w r := by omega
    have hwHi : w r ≤ 5013 := by omega
    obtain ⟨hl, a, v, haPos, haCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (K := 330) (cut := 111) (W := 1549) (gap := 2 ^ 1531)
        hrPos (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hEarlyCap
        (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hyShape hzShape hrShape
        (by decide +kernel) (by decide +kernel) (nine_binary_chain_upper_gap_1549 heHi he4)
    exact nine_binary_chain_no_congruence_330 hl hwLo hwHi haPos haCap hvPos hvCap hMod
  · rw [if_neg huEarly] at hEarlyCap
    have hwLo : 1789 ≤ w r := by omega
    have hwHi : w r ≤ 7921 := by omega
    obtain ⟨hl, a, v, haPos, haCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (K := 435) (cut := 76) (W := 1789) (gap := 2 ^ 1772)
        hrPos (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hEarlyCap
        (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hyShape hzShape hrShape
        (by decide +kernel) (by decide +kernel) (nine_binary_chain_upper_gap_1789 heHi he4)
    exact nine_binary_chain_no_congruence_435 hl hwLo hwHi haPos haCap hvPos hvCap hMod

#print axioms core45_nine_binary_chain_impossible

/-- With two steps from the binary seed excluded, the third parent lies
among the binary factors, the eleven factors or the eleven child. -/
theorem core45_nine_four_two_three_without_binary_chain {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 →
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ a ≠ x ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E ∨ a = r) ∧
        (∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅)) ∧
        (a ∈ B → m ≤ 8678) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
      haG, htBefore, hKind, hEdges, hCut⟩ :=
    core45_nine_four_two_three_direct_binary_low_cut h hS hm4 he4 hb hCore hCount hNine
  refine ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
    haG, htBefore, ?_, hEdges, hCut⟩
  rcases hKind with haB | haE | haR | haS
  · exact Or.inl haB
  · exact Or.inr (Or.inl haE)
  · exact Or.inr (Or.inr haR)
  · exact False.elim (core45_nine_binary_chain_impossible h hS hm4 he4 hb hCore
      hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst (by simpa only [haS] using hEdges))

#print axioms core45_nine_four_two_three_without_binary_chain

end OMA.Erdos1052Z11NineBinaryChainClose
