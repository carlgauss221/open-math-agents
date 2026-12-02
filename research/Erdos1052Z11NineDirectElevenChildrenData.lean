import Erdos1052Z11NineNonbinaryEarlyBudget
import Erdos1052Z11NineEarlySophiePairs
import Erdos1052Z11NineSmallSuccessorWeight
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty

namespace OMA.Erdos1052Z11NineDirectElevenChildrenData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineNonbinaryEarlyBudget (core45_nine_eleven_side_small_cofactors)
open OMA.Erdos1052Z11NineTerminalBinaryTopology (core45_nine_single_binary_child_of_eleven_third)
open OMA.Erdos1052Z11NineEarlySophiePairs (core45_nine_early_sophie_pairs)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000

/-- Exact successor equations and valuation bounds when both eleven-side
children are directly supplied by the two eleven factors. -/
theorem core45_nine_direct_eleven_children_data {n b x y z r s t a : ℕ}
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
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → x ∈ B → E = {y,z} → y ≠ z →
    N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t → a ∈ E →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
      2743 ≤ w r + w t ∧ w r + w t ≤ 4933 ∧
      j y + j z + j r + j t ≤ e ∧ e ≤ 379078 ∧
      10 ^ 45 < r ∧ 10 ^ 45 < t ∧ 122 * (y * z) = 1 + 11 ^ e ∧
      ∃ A D F H : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ 0 < H ∧ A * D * F * H ≤ 2 ^ 203 ∧
        y + 1 = 2 * 11 ^ j y * A * r * (if a = y then t else 1) ∧
        z + 1 = 2 * 11 ^ j z * D * (if a = z then t else 1) ∧
        r + 1 = 2 ^ w r * 11 ^ j r * F ∧ t + 1 = 2 ^ w t * 11 ^ j t * H := by
  intro P T G m e B E N C w j hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst haE hEdges
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
  let L (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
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
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1)
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hNeBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq ▸ hq)
  have hNeBN {p q : ℕ} (hp : p ∈ B) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBN hp (heq ▸ hq)
  have hNeEN {p q : ℕ} (hp : p ∈ E) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hEN hp (heq ▸ hq)
  obtain ⟨hmCases, cf, hPositive, hShape, _, hCap⟩ := core45_nine_eleven_side_small_cofactors
    h hS hm4 he4 hb hCore hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst
    (Or.inl haE) hEdges
  change m = 5314 ∨ m = 5318 at hmCases
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hCr : C r = ∅ := by
    simpa [hNeBN hxB hrN |>.symm, hNeEN hyE hrN |>.symm, hNeEN haE hrN |>.symm]
      using hEdges r hrG
  have hCt : C t = ∅ := by
    simpa [hNeBN hxB htN |>.symm, hNeEN hyE htN |>.symm, hNeEN haE htN |>.symm]
      using hEdges t htG
  have hCx : C x = {s} :=
    (core45_nine_single_binary_child_of_eleven_third h hS hm4 he4 hb hCore hxB hESet hNSet
      hrs (Or.inl haE) hEdges).1
  have hsDvd : s ∣ x + 1 :=
    (Finset.mem_filter.mp (show s ∈ C x by rw [hCx]; simp)).2
  obtain ⟨_, _, _, _, _, hUnion, _, hWeight⟩ :=
    core45_nine_early_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB (by omega)
  change L true ∪ L false = B at hUnion
  change ∀ sign x s, x ∈ L sign → s ∈ G → s ∣ x + 1 → w s ≤ (m / 2 - 1) / 2 - 15
    at hWeight
  have hxL : x ∈ L true ∪ L false := hUnion.symm ▸ hxB
  have hws : w s ≤ (m / 2 - 1) / 2 - 15 :=
    (Finset.mem_union.mp hxL).elim
      (fun hx => hWeight true x s hx hsG hsDvd)
      (fun hx => hWeight false x s hx hsG hsDvd)
  have hrNot : r ∉ ({s,t} : Finset ℕ) := by simp [hrs, hrt]
  have hNCard : N.card = 3 := by rw [hNSet, Finset.card_insert_of_notMem hrNot, Finset.card_pair hst]
  have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
  change (∑ p ∈ S, w p) ≤ 873 at hSmall
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hNCard, hNSet, Finset.sum_insert hrNot, Finset.sum_pair hst] at hSplit
  have hWLo : 2743 ≤ w r + w t := by omega
  have hWHi : w r + w t ≤ 4933 := by omega
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYDvd : Y ∣ 1 + 11 ^ e := by
    rw [← hYRaw]
    exact dvd_mul_left Y 122
  have hEProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  rw [hESet, Finset.prod_pair hyz] at hEProd
  have hRaw : 122 * (y * z) = 1 + 11 ^ e := by rw [hEProd, hYRaw]
  have hwEleven {p : ℕ} (hpE : p ∈ E) : w p = 1 := by
    have hpP := hGP (hEG hpE)
    have hpDvd : p ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hpE).2.trans hYDvd
    exact binary_weight_of_even_seed (a := 11) (j := e)
      (hPrime p hpP).1 (hPrime p hpP).2 (by omega)
      (by simpa only [Nat.add_comm] using hpDvd)
  have hyShape : y + 1 = 2 * 11 ^ j y * cf y * r * (if a = y then t else 1) := by
    by_cases hay : a = y
    · have hCy : C y = {r,t} := by
        simpa [hNeBE hxB hyE |>.symm, hay] using hEdges y hyG
      simp only [if_pos hay]
      simpa only [hwEleven hyE, pow_one, hCy, Finset.prod_pair hrt, Nat.mul_assoc]
        using hShape y hyG
    · have hCy : C y = {r} := by
        simpa [hNeBE hxB hyE |>.symm, Ne.symm hay] using hEdges y hyG
      simpa only [hwEleven hyE, pow_one, hCy, Finset.prod_singleton, if_neg hay, mul_one]
        using hShape y hyG
  have hzShape : z + 1 = 2 * 11 ^ j z * cf z * (if a = z then t else 1) := by
    by_cases haz : a = z
    · have hCz : C z = {t} := by
        simpa [hNeBE hxB hzE |>.symm, hyz.symm, haz] using hEdges z hzG
      simpa only [hwEleven hzE, pow_one, hCz, Finset.prod_singleton, if_pos haz]
        using hShape z hzG
    · have hCz : C z = ∅ := by
        simpa [hNeBE hxB hzE |>.symm, hyz.symm, Ne.symm haz] using hEdges z hzG
      simpa only [hwEleven hzE, pow_one, hCz, Finset.prod_empty, if_neg haz, mul_one]
        using hShape z hzG
  have hrShape : r + 1 = 2 ^ w r * 11 ^ j r * cf r := by
    simpa only [hCr, Finset.prod_empty, mul_one] using hShape r hrG
  have htShape : t + 1 = 2 ^ w t * 11 ^ j t * cf t := by
    simpa only [hCt, Finset.prod_empty, mul_one] using hShape t htG
  let J : Finset ℕ := {y,z,r,t}
  have hJP : J ⊆ P :=
    Finset.insert_subset (hGP hyG) (Finset.insert_subset (hGP hzG)
      (Finset.insert_subset (hGP hrG) (Finset.singleton_subset_iff.mpr (hGP htG))))
  have hBudget11 : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hJSum : (∑ p ∈ J, j p) = j y + j z + j r + j t := by
    rw [show J = insert y (insert z ({r,t} : Finset ℕ)) from rfl,
      Finset.sum_insert (show y ∉ ({z,r,t} : Finset ℕ) by
        simp [hyz, hNeEN hyE hrN, hNeEN hyE htN]),
      Finset.sum_insert (show z ∉ ({r,t} : Finset ℕ) by simp [hNeEN hzE hrN, hNeEN hzE htN]),
      Finset.sum_pair hrt]
    omega
  have hJLe : j y + j z + j r + j t ≤ e := by
    rw [← hJSum, hBudget11]
    exact Finset.sum_le_sum_of_subset_of_nonneg hJP (fun p _ _ => Nat.zero_le _)
  have hECard : E.card = 2 := by rw [hESet, Finset.card_pair hyz]
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hECard] at heBound
  have heHi : e ≤ 379078 := heBound
  exact ⟨hWLo, hWHi, hJLe, heHi, (Finset.mem_filter.mp hrG).2, (Finset.mem_filter.mp htG).2,
    hRaw, cf y, cf z, cf r, cf t, hPositive y hyG, hPositive z hzG, hPositive r hrG,
    hPositive t htG, hCap, hyShape, hzShape, hrShape, htShape⟩

#print axioms core45_nine_direct_eleven_children_data

end OMA.Erdos1052Z11NineDirectElevenChildrenData
