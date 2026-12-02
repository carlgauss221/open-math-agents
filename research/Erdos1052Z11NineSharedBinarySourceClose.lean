import Erdos1052Z11NineEarlySophiePairs
import Erdos1052Z11NineFourTwoThreeBinaryChildrenData
import Erdos1052Z11NineFourTwoThreeTopologyAndCuts
import Erdos1052Z11NineSharedBinaryEarlyGaps
import Erdos1052Z11NineSharedBinaryNoCongruence
import Erdos1052Z11NineTwoElevenAsymArithmetic

namespace OMA.Erdos1052Z11NineSharedBinarySourceClose

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11NineEarlySophiePairs (core45_nine_early_sophie_pairs)
open OMA.Erdos1052Z11NineThreeElevenEarlyCleanPairCost (core45_nine_three_eleven_early_clean_pair_budget)
open OMA.Erdos1052Z11NineFourTwoThreeBinaryChildrenData (core45_nine_four_two_three_binary_children_data)
open OMA.Erdos1052Z11NineFourTwoThreeTopologyAndCuts (core45_nine_four_two_three_topology_and_cuts)
open OMA.Erdos1052Z11NineSharedBinaryEarlyGaps (nine_shared_binary_upper_gap_1430 nine_shared_binary_upper_gap_1670)
open OMA.Erdos1052Z11NineSharedBinaryNoCongruence (nine_shared_binary_no_congruence_296 nine_shared_binary_no_congruence_401)
open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_asym_arithmetic)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 10000

/-- In the short window the two binary parents cannot come from one Sophie
pair while the eleven side has a single direct edge. -/
theorem core45_nine_same_sophie_pair_binary_sources_impossible {n b x y z r s t a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let F (blockSign : Bool) := (if blockSign then plusBlock (m / 2) else minusBlock (m / 2)).primeFactors
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 8314 → x ∈ F sign → a ∈ F sign →
    E = {y, z} → y ≠ z → N = {r, s, t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) → False := by
  intro P T G m e B E N C F hCount hNine hFourB hmHi hxF haF hESet hyz hNSet hrs hrt hst hEdges
  let u := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hm : m = 2 * u := by dsimp only [u]; omega
  obtain ⟨huLo, huHi, huRange, huMem, hDisj, hUnion, hCardTwo, hChildWeight⟩ :=
    core45_nine_early_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB hmHi
  change F true ∪ F false = B at hUnion
  change Disjoint (F true) (F false) at hDisj
  have hFB : F sign ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hxB := hFB hxF
  have haB := hFB haF
  obtain ⟨cf, hPositive, hJoint, hShape, hwBinary, _, _, hrPos, hyShape, hzShape, hrShape,
      hRaw, hje, hke, heHi, hmBudget, hwBudget⟩ :=
    core45_nine_four_two_three_binary_children_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  change ∀ p ∈ B, w p = 1 at hwBinary
  change m ≤ 1258 + w r + w s + w t at hmBudget
  change w r + 385 ≤ m at hwBudget
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hxG := hBG hxB
  have haG := hBG haB
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htN : t ∈ N := hNSet.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hyG := hEG hyE
  have hzG := hEG hzE
  have hrG := hNG hrN
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp))))
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  let W := F (!sign)
  have hWB : W ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_left
    · exact hUnion ▸ Finset.subset_union_right
  have hWDisj : Disjoint (F sign) W := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hsLink : s ∣ x + 1 := by
    have hCs : s ∈ C x := by
      rw [hEdges x hxG, if_pos rfl]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    exact (Finset.mem_filter.mp hCs).2
  have htLink : t ∣ a + 1 := by
    have hCt : t ∈ C a := by
      rw [hEdges a haG, if_pos rfl]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    exact (Finset.mem_filter.mp hCt).2
  have hsWeight : w s ≤ (u - 1) / 2 - 15 := hChildWeight sign x s hxF (hNG hsN) hsLink
  have htWeight : w t ≤ (u - 1) / 2 - 15 := hChildWeight sign a t haF (hNG htN) htLink
  have hWForm (p : ℕ) (hp : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hWB hp
    have hpG := hBG hpB
    have hpx : p ≠ x := fun heq => Finset.disjoint_left.mp hWDisj hxF (heq ▸ hp)
    have hpy : p ≠ y := fun heq => Finset.disjoint_left.mp hBE hpB (heq.symm ▸ hyE)
    have hpa : p ≠ a := fun heq => Finset.disjoint_left.mp hWDisj haF (heq ▸ hp)
    simpa only [hwBinary p hpB, pow_one, hEdges p hpG, if_neg hpx, if_neg hpy, if_neg hpa,
      Finset.empty_union, Finset.prod_empty, mul_one] using hShape p hpG
  have hRest := core45_nine_three_eleven_early_clean_pair_budget (cf := cf) h hS hm4 he4 hb hCore
    (!sign) hCount hNine huLo (huHi.trans (by decide)) huMem hPositive hJoint hWForm (hCardTwo (!sign))
  change (∏ p ∈ G \ W, cf p) ≤ 2 ^ (if u ≤ 2699 then 375 else 253) at hRest
  have hSub : ({y, z, r} : Finset ℕ) ⊆ G \ W := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_sdiff.mpr ⟨hyG, fun hpW => Finset.disjoint_left.mp hBE (hWB hpW) hyE⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_sdiff.mpr ⟨hzG, fun hpW => Finset.disjoint_left.mp hBE (hWB hpW) hzE⟩
    have : p = r := Finset.mem_singleton.mp hp
    subst p
    exact Finset.mem_sdiff.mpr ⟨hrG, fun hpW => Finset.disjoint_left.mp hBN (hWB hpW) hrN⟩
  have hyr : y ≠ r := fun heq => Finset.disjoint_left.mp hEN hyE (heq ▸ hrN)
  have hzr : z ≠ r := fun heq => Finset.disjoint_left.mp hEN hzE (heq ▸ hrN)
  have hCap : cf y * cf z * cf r ≤ 2 ^ (if u ≤ 2699 then 375 else 253) := calc
    _ = ∏ p ∈ ({y, z, r} : Finset ℕ), cf p := by
      rw [Finset.prod_insert (show y ∉ ({z, r} : Finset ℕ) by simp [hyz, hyr]),
        Finset.prod_pair hzr, Nat.mul_assoc]
    _ ≤ ∏ p ∈ G \ W, cf p := Finset.prod_le_prod_of_subset_of_one_le' hSub
      (fun p hp _ => Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1))
    _ ≤ _ := hRest
  by_cases huEarly : u ≤ 2699
  · rw [if_pos huEarly] at hCap
    have hwLo : 1430 ≤ w r := by omega
    have hwHi : w r ≤ 5013 := by omega
    obtain ⟨hl, a, v, haPos, haCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (K := 296) (cut := 111) (W := 1430) (gap := 2 ^ 1414)
        hrPos (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hCap
        (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hyShape hzShape hrShape
        (by decide +kernel) (by decide +kernel) (nine_shared_binary_upper_gap_1430 heHi he4)
    exact nine_shared_binary_no_congruence_296 hl hwLo hwHi haPos haCap hvPos hvCap hMod
  · rw [if_neg huEarly] at hCap
    have hwLo : 1670 ≤ w r := by omega
    have hwHi : w r ≤ 7921 := by omega
    obtain ⟨hl, a, v, haPos, haCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (K := 401) (cut := 76) (W := 1670) (gap := 2 ^ 1653)
        hrPos (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hCap
        (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hyShape hzShape hrShape
        (by decide +kernel) (by decide +kernel) (nine_shared_binary_upper_gap_1670 heHi he4)
    exact nine_shared_binary_no_congruence_401 hl hwLo hwHi haPos haCap hvPos hvCap hMod

#print axioms core45_nine_same_sophie_pair_binary_sources_impossible

/-- The three-edge topology for the last allocation has distinct parents
for the two binary edges whenever the third parent is binary. -/
theorem core45_nine_four_two_three_without_shared_binary_parent {n b : ℕ}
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
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E ∨ a = r ∨ a = s) ∧
        (∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅)) ∧ (a ∈ B → m < 16986) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, haG,
      htBefore, hKind, hEdges, hHighCut, hShortCut⟩ :=
    core45_nine_four_two_three_topology_and_cuts h hS hm4 he4 hb hCore hCount hNine
  have haNe : a ≠ x := by
    intro haEq
    have hmShort := hShortCut haEq
    subst a
    obtain ⟨_, _, _, _, _, hUnion, _, _⟩ :=
      core45_nine_early_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB hmShort
    rcases Finset.mem_union.mp (hUnion.symm ▸ hxB) with hxPlus | hxMinus
    · exact core45_nine_same_sophie_pair_binary_sources_impossible h hS hm4 he4 hb hCore true
        hCount hNine hFourB hmShort hxPlus hxPlus hESet hyz hNSet hrs hrt hst hEdges
    · exact core45_nine_same_sophie_pair_binary_sources_impossible h hS hm4 he4 hb hCore false
        hCount hNine hFourB hmShort hxMinus hxMinus hESet hyz hNSet hrs hrt hst hEdges
  exact ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, haNe,
    haG, htBefore, hKind, hEdges, hHighCut⟩

#print axioms core45_nine_four_two_three_without_shared_binary_parent

end OMA.Erdos1052Z11NineSharedBinarySourceClose
