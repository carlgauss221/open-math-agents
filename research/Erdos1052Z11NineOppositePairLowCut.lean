import Erdos1052Z11NineOppositePairBudgetCut
import Erdos1052Z11SophieLargeCompanionWeight
import Erdos1052Z11NineOppositePairLowOccupiedBudget
import Erdos1052Z11NineOppositePairLowGap
import Erdos1052Z11NineOppositePairLowNoCongruence

namespace OMA.Erdos1052Z11NineOppositePairLowCut

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineOppositeBinarySophiePairs (core45_nine_two_binary_children_in_opposite_pairs)
open OMA.Erdos1052Z11NineOppositePairBudgetCut
  (core45_nine_two_direct_binary_edges_m_le_9122 core45_nine_four_two_three_direct_binary_cut)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)
open OMA.Erdos1052Z11NineOppositePairLowEleven (core45_nine_sophie_pair_low_eleven_weight)
open OMA.Erdos1052Z11NineOppositePairLowOccupiedBudget (nine_occupied_sophie_pair_cost_4547_4561)
open OMA.Erdos1052Z11NineOppositePairCofactorData (core45_nine_opposite_pair_cofactor_data)
open OMA.Erdos1052Z11NineFourTwoThreeBinaryChildrenData (core45_nine_four_two_three_binary_children_data)
open OMA.Erdos1052Z11SophieLargeCompanionWeight (sophie_pair_child_weight_le_36)
open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_asym_arithmetic)
open OMA.Erdos1052Z11NineOppositePairLowGap (nine_opposite_pair_upper_gap_3362)
open OMA.Erdos1052Z11NineOppositePairLowNoCongruence (nine_opposite_pair_no_congruence_653)
open private remaining_cofactor_budget from Erdos1052Z11NineOppositePairBudgetCut
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 20000

/-- The larger Sophie companion scale excludes the two upper half valuations
4547 and 4561 when both binary children are direct. -/
theorem core45_nine_two_direct_binary_edges_m_le_8678 {n b x y z r s t a : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 16986 → x ∈ B → a ∈ B → a ≠ x →
    E = {y, z} → y ≠ z → N = {r, s, t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) →
      m ≤ 8678 := by
  intro P T G m e B E N C hCount hNine hFourB hmHigh hxB haB hax
    hESet hyz hNSet hrs hrt hst hEdges
  let u := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hm : m = 2 * u := by dsimp only [u]; omega
  obtain ⟨_, _, _, _, sign, q, v, hqx, hva, hxPair, haPair, hxProduct, haProduct⟩ :=
    core45_nine_two_binary_children_in_opposite_pairs h hS hm4 he4 hb hCore hCount hNine
      hFourB hmHigh hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  change Q sign = x * q at hxProduct
  change Q (!sign) = a * v at haProduct
  have hm9122 : m ≤ 9122 :=
    core45_nine_two_direct_binary_edges_m_le_9122 h hS hm4 he4 hb hCore hCount hNine
      hFourB hmHigh hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 4561 := by omega
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have huMod : u % 8 = 1 ∨ u % 8 = 3 := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have huShort := nine_two_eleven_short_index_mem hIndex huLo (huHi.trans (by decide)) huMod
  have hCases := (by decide +kernel : ∀ i ∈ nineTwoElevenShortIndices, i ≤ 4561 →
    i ≤ 4339 ∨ i = 4547 ∨ i = 4561) u huShort huHi
  rcases hCases with huSmall | huTwo
  · omega
  have huBig : 4547 ≤ u := by
    rcases huTwo with hu | hu <;> omega
  have hmLo : 8314 ≤ m := by omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨cf, hPositive, hCap, hrPos, hxSucc, hqSucc, hsSucc, haSucc, hvSucc, htSucc,
      hySucc, hzSucc, hrSucc, hRaw, hje, hke, heHi, hwBudget, hAll⟩ :=
    core45_nine_opposite_pair_cofactor_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges sign hxPair haPair hqx hva
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmBudget, _⟩ :=
    core45_nine_four_two_three_binary_children_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges
  change m ≤ 1258 + w r + w s + w t at hmBudget
  change w r + 385 ≤ m at hwBudget
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBig (p : ℕ) (hp : p ∈ G) : 10 ^ 45 < p := (Finset.mem_filter.mp hp).2
  have hOdd (p : ℕ) (hp : p ∈ G) : Odd p := by
    have hPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp)))
    exact hPrime.odd_of_ne_two (fun hEq => ((by decide : ¬ (10 : ℕ) ^ 45 < 2) (hEq ▸ hBig p hp)))
  have hLeftG {p : ℕ} (hp : p ∈ ({x,q,s} : Finset ℕ)) : p ∈ G :=
    hAll (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hRightG {p : ℕ} (hp : p ∈ ({a,v,t} : Finset ℕ)) : p ∈ G :=
    hAll (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hPosLeft {p : ℕ} (hp : p ∈ ({x,q,s} : Finset ℕ)) : 0 < cf p :=
    hPositive p (hLeftG hp)
  have hPosRight {p : ℕ} (hp : p ∈ ({a,v,t} : Finset ℕ)) : 0 < cf p :=
    hPositive p (hRightG hp)
  have hPosRest {p : ℕ} (hp : p ∈ ({y,z,r} : Finset ℕ)) : 0 < cf p :=
    hPositive p (hAll (Finset.mem_union_right _ hp))
  have hWeight {p q child : ℕ} (sign : Bool) (hProduct : Q sign = p * q)
      (hp : p ∈ G) (hq : q ∈ G) (hChild : child ∈ G) (hLink : child ∣ p + 1) :
      w child ≤ (u - 1) / 2 - 36 :=
    sophie_pair_child_weight_le_36 huOdd huLo sign hProduct (hBig q hq)
      ((by decide : (3 : ℕ) ≤ 10 ^ 45).trans (hBig p hp).le)
      (hOdd p hp) (hOdd child hChild) hLink
  have hsLink : s ∣ x + 1 := hxSucc ▸ dvd_mul_left _ _
  have htLink : t ∣ a + 1 := haSucc ▸ dvd_mul_left _ _
  have hws := hWeight sign hxProduct (hLeftG (by simp)) (hLeftG (by simp))
    (hLeftG (by simp)) hsLink
  have hwt := hWeight (!sign) haProduct (hRightG (by simp)) (hRightG (by simp))
    (hRightG (by simp)) htLink
  have hxLow := core45_nine_sophie_pair_low_eleven_weight h hS hm4 he4 hb hCore
    sign hCount hNine hmLo hxPair
  have haLow := core45_nine_sophie_pair_low_eleven_weight h hS hm4 he4 hb hCore
    (!sign) hCount hNine hmLo haPair
  have hLeft := nine_occupied_sophie_pair_cost_4547_4561 sign huTwo hxProduct
    (hPosLeft (by simp)) (hPosLeft (by simp)) (hPosLeft (by simp))
    hxSucc hqSucc hsSucc (show w s ≤ (u - 1) / 2 + 5 by omega) hxLow
  have hRight := nine_occupied_sophie_pair_cost_4547_4561 (!sign) huTwo haProduct
    (hPosRight (by simp)) (hPosRight (by simp)) (hPosRight (by simp))
    haSucc hvSucc htSucc (show w t ≤ (u - 1) / 2 + 5 by omega) haLow
  have hBudget : cf y * cf z * cf r ≤ 2 ^ 1068 :=
    remaining_cofactor_budget hCap hLeft.le hRight.le (by decide)
  have hwLo : 3362 ≤ w r := by omega
  have hwHi : w r ≤ 8737 := by omega
  obtain ⟨hl, p, z', hpPos, hpCap, hzPos, hzCap, hMod⟩ :=
    two_eleven_asym_arithmetic (K := 653) (cut := 312) (W := 3362) (gap := 2 ^ 3342)
      hrPos (hPosRest (by simp)) (hPosRest (by simp)) (hPosRest (by simp)) hBudget
      (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hySucc hzSucc hrSucc
      (by decide +kernel) (by decide +kernel) (nine_opposite_pair_upper_gap_3362 heHi he4)
  exact False.elim (nine_opposite_pair_no_congruence_653 hl hwLo hwHi hpPos hpCap hzPos hzCap hMod)

#print axioms core45_nine_two_direct_binary_edges_m_le_8678

/-- The two direct binary edges give the lower cap within the full
three-edge classification. -/
theorem core45_nine_four_two_three_direct_binary_low_cut {n b : ℕ}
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
            (if p = a then {t} else ∅)) ∧
        (a ∈ B → m ≤ 8678) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
      haG, htBefore, hKind, hEdges, hCut⟩ :=
    core45_nine_four_two_three_direct_binary_cut h hS hm4 he4 hb hCore hCount hNine
  refine ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
    haG, htBefore, hKind, hEdges, ?_⟩
  intro haB
  exact core45_nine_two_direct_binary_edges_m_le_8678 h hS hm4 he4 hb hCore hCount hNine
    hFourB ((hCut haB).trans_lt (by decide)) hxB haB hax hESet hyz hNSet hrs hrt hst hEdges

#print axioms core45_nine_four_two_three_direct_binary_low_cut

end OMA.Erdos1052Z11NineOppositePairLowCut
