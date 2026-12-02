import Erdos1052Z11NineOppositeBinaryBlocks
import Erdos1052Z11NineMiddleSophiePairs
import Erdos1052Z11SophiePairBinaryChildWeight
import Erdos1052Z11NineSharedBinarySourceClose

namespace OMA.Erdos1052Z11NineOppositeBinarySophiePairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineEarlySophiePairs (core45_nine_early_sophie_pairs)
open OMA.Erdos1052Z11NineMiddleSophiePairs (core45_nine_middle_sophie_pairs)
open OMA.Erdos1052Z11NineOppositeBinaryBlocks (core45_nine_two_binary_sources_opposite_blocks)
open OMA.Erdos1052Z11SophiePairBinaryChildWeight (sophie_pair_child_weight_le)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineSharedBinarySourceClose (core45_nine_four_two_three_without_shared_binary_parent)
open OMA.Erdos1052Z11NineFourTwoThreeBinaryChildrenData (core45_nine_four_two_three_binary_children_data)
open OMA.Erdos1052Z11NineTwoElevenDirectIdleHigh
  (ordinary_cofactor_odd_of_exact_binary_weight two_eleven_direct_idle_high_impossible)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 16000

/-- Each binary supplier belongs to its own Sophie pair. The companion
bounds for their children sharpen the lower bound on the eleven child's weight. -/
theorem core45_nine_two_binary_children_in_opposite_pairs {n b x y z r s t a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 16986 → x ∈ B → a ∈ B → a ≠ x →
    E = {y, z} → y ≠ z → N = {r, s, t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
      m < 16906 ∧ u ≤ 1227 + w r ∧ w s ≤ (u - 1) / 2 - 15 ∧ w t ≤ (u - 1) / 2 - 15 ∧
      ∃ (sign : Bool) (q v : ℕ), q ≠ x ∧ v ≠ a ∧
        (Q sign).primeFactors = {x, q} ∧ (Q (!sign)).primeFactors = {a, v} ∧
        Q sign = x * q ∧ Q (!sign) = a * v := by
  intro P T G m u e B E N C Q w hCount hNine hFourB hmHi hxB haB hax
    hESet hyz hNSet hrs hrt hst hEdges
  let F (sign : Bool) := (Q sign).primeFactors
  let j (p : ℕ) := padicValNat 11 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hm : m = 2 * u := by dsimp only [u]; omega
  obtain ⟨_, hUnion, hPlusProd, hMinusProd⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine
      (show 2503 ≤ u by omega)
  change F true ∪ F false = B at hUnion
  have hFB (sign : Bool) : F sign ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hProd (sign : Bool) : (∏ p ∈ F sign, p) = Q sign := by
    cases sign
    · exact hMinusProd
    · exact hPlusProd
  have hCardTwo (sign : Bool) : (F sign).card = 2 := by
    by_cases hmEarly : m < 8314
    · obtain ⟨_, _, _, _, _, _, hCards, _⟩ :=
        core45_nine_early_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB hmEarly
      exact hCards sign
    · exact core45_nine_middle_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB
        (by omega) (hmHi.trans (by decide)) sign
  obtain ⟨sign, hxF, haF⟩ := core45_nine_two_binary_sources_opposite_blocks h hS hm4 he4 hb hCore
    hCount hNine hxB haB hESet hyz hNSet hrs hrt hst hEdges hFourB hmHi hax
  change x ∈ F sign at hxF
  change a ∈ F (!sign) at haF
  have hCompanion (sign : Bool) (p : ℕ) (hp : p ∈ F sign) :
      ∃ q ∈ F sign, q ≠ p ∧ F sign = {p, q} ∧ Q sign = p * q := by
    have hSize : ((F sign).erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp, hCardTwo sign]
    obtain ⟨q, hErase⟩ := Finset.card_eq_one.mp hSize
    obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp
      (hErase.symm ▸ Finset.mem_singleton_self q : q ∈ (F sign).erase p)
    have hPair : F sign = {p, q} := by rw [← Finset.insert_erase hp, hErase]
    have hQEq : Q sign = p * q := by rw [← hProd sign, hPair, Finset.prod_pair hqp.symm]
    exact ⟨q, hqF, hqp, hPair, hQEq⟩
  obtain ⟨q, hqF, hqx, hxPair, hxProduct⟩ := hCompanion sign x hxF
  obtain ⟨v, hvF, hva, haPair, haProduct⟩ := hCompanion (!sign) a haF
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBig (p : ℕ) (hp : p ∈ G) : 10 ^ 45 < p := (Finset.mem_filter.mp hp).2
  have hOdd (p : ℕ) (hp : p ∈ G) : Odd p := by
    have hPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp)))
    exact hPrime.odd_of_ne_two (fun hEq => ((by decide : ¬ (10 : ℕ) ^ 45 < 2) (hEq ▸ hBig p hp)))
  have hsG : s ∈ G := hNG (hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htG : t ∈ G := hNG (hNSet.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hxG := hBG hxB
  have haG := hBG haB
  have hCs : s ∈ C x := by
    rw [hEdges x hxG, if_pos rfl]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hCt : t ∈ C a := by
    rw [hEdges a haG, if_pos rfl]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hWeight {p q s : ℕ} (sign : Bool) (hpG : p ∈ G) (hqF : q ∈ F sign)
      (hsG : s ∈ G) (hQEq : Q sign = p * q) (hChild : s ∈ C p) :
      w s ≤ (u - 1) / 2 - 15 :=
    sophie_pair_child_weight_le huOdd huLo sign hQEq
      ((by decide +kernel : (2 : ℕ) ^ 64 ≤ 10 ^ 45).trans (hBig q (hBG (hFB sign hqF))).le)
      ((by decide : (3 : ℕ) ≤ 10 ^ 45).trans (hBig p hpG).le) (hOdd p hpG) (hOdd s hsG)
      (Finset.mem_filter.mp hChild).2
  have hsWeight := hWeight sign hxG hqF hsG hxProduct hCs
  have htWeight := hWeight (!sign) haG hvF htG haProduct hCt
  obtain ⟨cf, hPositive, hJoint, hShape, _, _, _, hrPos, hyShape, hzShape, hrShape,
      hRaw, hje, hke, heHi, hmBudget, hwBudget⟩ :=
    core45_nine_four_two_three_binary_children_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges
  change m ≤ 1258 + w r + w s + w t at hmBudget
  change w r + 385 ≤ m at hwBudget
  have hwR : u ≤ 1227 + w r := by omega
  refine ⟨?_, hwR, hsWeight, htWeight, sign, q, v, hqx, hva, hxPair, haPair, hxProduct, haProduct⟩
  by_contra! hmLow
  have hwLo : 7226 ≤ w r := by omega
  have hwHi : w r ≤ 213670 := by omega
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hyG := hEG hyE
  have hzG := hEG hzE
  have hrG := hNG hrN
  have hYRaw {p : ℕ} (hp : p ∈ E) : p ∣ 1 + 11 ^ e :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd
      (show 122 ∣ 1 + 11 ^ e from ⟨y * z, hRaw.symm⟩))
  have hrNot : ¬ r ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hrN).2.2
  have hyr : y ≠ r := fun hEq => hrNot (hEq ▸ hYRaw hyE)
  have hzr : z ≠ r := fun hEq => hrNot (hEq ▸ hYRaw hzE)
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hSub : ({y, z, r} : Finset ℕ) ⊆ G :=
    Finset.insert_subset hyG (Finset.insert_subset hzG (Finset.singleton_subset_iff.mpr hrG))
  have hCap : cf y * cf z * cf r ≤ 10 ^ 508 := calc
    _ = ∏ p ∈ ({y, z, r} : Finset ℕ), cf p := by
      rw [Finset.prod_insert (show y ∉ ({z, r} : Finset ℕ) by simp [hyz, hyr]),
        Finset.prod_pair hzr, Nat.mul_assoc]
    _ ≤ ∏ p ∈ G, cf p := Finset.prod_le_prod_of_subset_of_one_le' hSub
      (fun p hp _ => Nat.succ_le_of_lt (hPositive p hp))
    _ ≤ _ := hJoint
  have hOddCf (p : ℕ) (hp : p ∈ G) : Odd (cf p) := by
    apply ordinary_cofactor_odd_of_exact_binary_weight (u := p + 1)
      (v := 11 ^ j p * ∏ q ∈ C p, q) (Nat.succ_ne_zero p)
    change p + 1 = 2 ^ w p * (11 ^ j p * ∏ q ∈ C p, q) * cf p
    rw [hShape p hp]
    ring
  have hProductOdd : Odd (cf y * cf z * cf r) := ((hOddCf y hyG).mul (hOddCf z hzG)).mul (hOddCf r hrG)
  have hCapLt : cf y * cf z * cf r < 10 ^ 508 := lt_of_le_of_ne hCap
    (fun heq => (by decide +kernel : ¬ Odd ((10 : ℕ) ^ 508)) (heq ▸ hProductOdd))
  have hCapTight : cf y * cf z * cf r ≤ 10 ^ 508 - 1 := by omega
  exact two_eleven_direct_idle_high_impossible hrPos (hPositive y hyG)
    (hPositive z hzG) (hPositive r hrG) hCapTight hwLo hwHi heHi he4 hje hke rfl
    hRaw hyShape hzShape hrShape

#print axioms core45_nine_two_binary_children_in_opposite_pairs

/-- The three-edge topology includes the Sophie pairs and sharper weight
bounds whenever the third parent is binary. -/
theorem core45_nine_four_two_three_binary_pair_topology {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 →
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ a ≠ x ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E ∨ a = r ∨ a = s) ∧
        (∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅)) ∧
        (a ∈ B → m < 16906 ∧ u ≤ 1227 + w r ∧
          w s ≤ (u - 1) / 2 - 15 ∧ w t ≤ (u - 1) / 2 - 15 ∧
          ∃ (sign : Bool) (q v : ℕ), q ≠ x ∧ v ≠ a ∧
            (Q sign).primeFactors = {x, q} ∧ (Q (!sign)).primeFactors = {a, v} ∧
            Q sign = x * q ∧ Q (!sign) = a * v) := by
  intro P T G m u e B E N C Q w hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
      haG, htBefore, hKind, hEdges, hCut⟩ :=
    core45_nine_four_two_three_without_shared_binary_parent h hS hm4 he4 hb hCore hCount hNine
  refine ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
    haG, htBefore, hKind, hEdges, ?_⟩
  intro haB
  exact core45_nine_two_binary_children_in_opposite_pairs h hS hm4 he4 hb hCore hCount hNine
    hFourB (hCut haB) hxB haB hax hESet hyz hNSet hrs hrt hst hEdges

#print axioms core45_nine_four_two_three_binary_pair_topology

end OMA.Erdos1052Z11NineOppositeBinarySophiePairs
