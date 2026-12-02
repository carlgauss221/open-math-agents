import Erdos1052Z11NineOppositeBinarySophiePairs
import Erdos1052Z11NineOppositePairHalfCases
import Erdos1052Z11NineOppositePairLowEleven
import Erdos1052Z11NineOppositePairOccupiedBudget
import Erdos1052Z11NineOppositePairCofactorData
import Erdos1052Z11NineOppositePairBudgetGaps
import Erdos1052Z11NineOppositePairBudgetNoCongruence

namespace OMA.Erdos1052Z11NineOppositePairBudgetCut

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineOppositeBinarySophiePairs
  (core45_nine_two_binary_children_in_opposite_pairs core45_nine_four_two_three_binary_pair_topology)
open OMA.Erdos1052Z11NineOppositePairHalfCases
  (oppositePairHighIndexCandidates opposite_pair_high_index_range core45_nine_opposite_pair_half_cases)
open OMA.Erdos1052Z11NineOppositePairLowEleven (core45_nine_sophie_pair_low_eleven_weight)
open OMA.Erdos1052Z11NineOppositePairOccupiedBudget
  (oppositePairHighIndices nine_occupied_sophie_pair_cost_4657 nine_occupied_sophie_pair_cost_after_5081)
open OMA.Erdos1052Z11NineOppositePairCofactorData (core45_nine_opposite_pair_cofactor_data)
open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_asym_arithmetic)
open OMA.Erdos1052Z11NineOppositePairBudgetGaps
  (nine_opposite_pair_upper_gap_3430 nine_opposite_pair_upper_gap_3854)
open OMA.Erdos1052Z11NineOppositePairBudgetNoCongruence
  (nine_opposite_pair_no_congruence_678 nine_opposite_pair_no_congruence_814)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 20000

private theorem remaining_cofactor_budget {x y z a b : ℕ}
    (hCap : x * y * z ≤ 10 ^ 508)
    (hx : (2 : ℕ) ^ a ≤ x) (hy : (2 : ℕ) ^ a ≤ y)
    (hab : a + a + b = 1688) : z ≤ (2 : ℕ) ^ b := by
  have hTotal : (2 : ℕ) ^ a * 2 ^ a * z ≤ 2 ^ a * 2 ^ a * 2 ^ b := calc
    _ ≤ x * y * z := Nat.mul_le_mul_right z (Nat.mul_le_mul hx hy)
    _ ≤ 10 ^ 508 := hCap
    _ ≤ 2 ^ (1688 : ℕ) := by decide +kernel
    _ = _ := by rw [← pow_add, ← pow_add, hab]
  exact Nat.le_of_mul_le_mul_left hTotal (by positivity)

/-- The occupied Sophie pairs leave too small a cofactor budget for the
eleven edge if the binary half valuation reaches 4657. -/
theorem core45_nine_two_direct_binary_edges_m_le_9122 {n b x y z r s t a : ℕ}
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
      m ≤ 9122 := by
  intro P T G m e B E N C hCount hNine hFourB hmHigh hxB haB hax
    hESet hyz hNSet hrs hrt hst hEdges
  let u := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hm : m = 2 * u := by dsimp only [u]; omega
  obtain ⟨hmHi, hwr, hws, hwt, sign, q, v, hqx, hva, hxPair, haPair, hxProduct, haProduct⟩ :=
    core45_nine_two_binary_children_in_opposite_pairs h hS hm4 he4 hb hCore hCount hNine
      hFourB hmHigh hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  change u ≤ 1227 + w r at hwr
  change w s ≤ (u - 1) / 2 - 15 at hws
  change w t ≤ (u - 1) / 2 - 15 at hwt
  change Q sign = x * q at hxProduct
  change Q (!sign) = a * v at haProduct
  have hCases : u ≤ 4561 ∨ u = 4657 ∨ u ∈ oppositePairHighIndexCandidates :=
    core45_nine_opposite_pair_half_cases h hS hm4 he4 hb hCore hCount hNine hmHi
  rcases hCases with huSmall | huRange
  · omega
  have huBig : 4657 ≤ u := by
    rcases huRange with hu | hu
    · omega
    · exact (by decide : 4657 ≤ 5081).trans (opposite_pair_high_index_range hu).1
  have hmLo : 8314 ≤ m := by omega
  obtain ⟨cf, hPositive, hCap, hrPos, hxSucc, hqSucc, hsSucc, haSucc, hvSucc, htSucc,
      hySucc, hzSucc, hrSucc, hRaw, hje, hke, heHi, hwBudget, hAll⟩ :=
    core45_nine_opposite_pair_cofactor_data h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges sign hxPair haPair hqx hva
  change w r + 385 ≤ m at hwBudget
  have hPosLeft {p : ℕ} (hp : p ∈ ({x,q,s} : Finset ℕ)) : 0 < cf p :=
    hPositive p (hAll (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
  have hPosRight {p : ℕ} (hp : p ∈ ({a,v,t} : Finset ℕ)) : 0 < cf p :=
    hPositive p (hAll (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
  have hPosRest {p : ℕ} (hp : p ∈ ({y,z,r} : Finset ℕ)) : 0 < cf p :=
    hPositive p (hAll (Finset.mem_union_right _ hp))
  have hxLow := core45_nine_sophie_pair_low_eleven_weight h hS hm4 he4 hb hCore
    sign hCount hNine hmLo hxPair
  have haLow := core45_nine_sophie_pair_low_eleven_weight h hS hm4 he4 hb hCore
    (!sign) hCount hNine hmLo haPair
  exfalso
  rcases huRange with hu | hu
  · have hProduct4657 (sign : Bool) {p q : ℕ} (hProduct : Q sign = p * q) :
        (if sign then plusBlock 4657 else minusBlock 4657) = p * q := by
      change (if sign then plusBlock u else minusBlock u) = p * q at hProduct
      simpa only [hu] using hProduct
    have hLeft := nine_occupied_sophie_pair_cost_4657 sign (hProduct4657 sign hxProduct)
      (hPosLeft (by simp)) (hPosLeft (by simp)) (hPosLeft (by simp))
      hxSucc hqSucc hsSucc (show w s ≤ (4657 - 1) / 2 + 5 by omega) hxLow
    have hRight := nine_occupied_sophie_pair_cost_4657 (!sign) (hProduct4657 (!sign) haProduct)
      (hPosRight (by simp)) (hPosRight (by simp)) (hPosRight (by simp))
      haSucc hvSucc htSucc (show w t ≤ (4657 - 1) / 2 + 5 by omega) haLow
    have hBudget : cf y * cf z * cf r ≤ 2 ^ 1052 :=
      remaining_cofactor_budget hCap hLeft.le hRight.le (by decide)
    have hwLo : 3430 ≤ w r := by omega
    have hwHi : w r ≤ 8929 := by omega
    obtain ⟨hl, p, z', hpPos, hpCap, hzPos, hzCap, hMod⟩ :=
      two_eleven_asym_arithmetic (K := 678) (cut := 307) (W := 3430) (gap := 2 ^ 3412)
        hrPos (hPosRest (by simp)) (hPosRest (by simp)) (hPosRest (by simp)) hBudget
        (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hySucc hzSucc hrSucc
        (by decide +kernel) (by decide +kernel) (nine_opposite_pair_upper_gap_3430 heHi he4)
    exact nine_opposite_pair_no_congruence_678 hl hwLo hwHi hpPos hpCap hzPos hzCap hMod
  · obtain ⟨huLo, huHi⟩ := opposite_pair_high_index_range hu
    have huMember : u ∈ oppositePairHighIndices :=
      (by decide +kernel : oppositePairHighIndexCandidates = oppositePairHighIndices) ▸ hu
    have hLeft := nine_occupied_sophie_pair_cost_after_5081 sign huMember hxProduct
      (hPosLeft (by simp)) (hPosLeft (by simp)) (hPosLeft (by simp))
      hxSucc hqSucc hsSucc (show w s ≤ (u - 1) / 2 + 5 by omega) hxLow
    have hRight := nine_occupied_sophie_pair_cost_after_5081 (!sign) huMember haProduct
      (hPosRight (by simp)) (hPosRight (by simp)) (hPosRight (by simp))
      haSucc hvSucc htSucc (show w t ≤ (u - 1) / 2 + 5 by omega) haLow
    have hBudget : cf y * cf z * cf r ≤ 2 ^ 1008 :=
      remaining_cofactor_budget hCap hLeft.le hRight.le (by decide)
    have hwLo : 3854 ≤ w r := by omega
    have hwHi : w r ≤ 16369 := by omega
    obtain ⟨hl, p, z', hpPos, hpCap, hzPos, hzCap, hMod⟩ :=
      two_eleven_asym_arithmetic (K := 814) (cut := 294) (W := 3854) (gap := 2 ^ 3837)
        hrPos (hPosRest (by simp)) (hPosRest (by simp)) (hPosRest (by simp)) hBudget
        (by decide +kernel) (by decide) hwLo hje hke rfl hRaw hySucc hzSucc hrSucc
        (by decide +kernel) (by decide +kernel) (nine_opposite_pair_upper_gap_3854 heHi he4)
    exact nine_opposite_pair_no_congruence_814 hl hwLo hwHi hpPos hpCap hzPos hzCap hMod

#print axioms core45_nine_two_direct_binary_edges_m_le_9122

/-- In the last nine-large topology the third parent can be binary
only below the reduced binary valuation cutoff. -/
theorem core45_nine_four_two_three_direct_binary_cut {n b : ℕ}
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
        (a ∈ B → m ≤ 9122) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
      haG, htBefore, hKind, hEdges, hCut⟩ :=
    core45_nine_four_two_three_binary_pair_topology h hS hm4 he4 hb hCore hCount hNine
  refine ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
    haG, htBefore, hKind, hEdges, ?_⟩
  intro haB
  exact core45_nine_two_direct_binary_edges_m_le_9122 h hS hm4 he4 hb hCore hCount hNine
    hFourB ((hCut haB).1.trans (by decide)) hxB haB hax hESet hyz hNSet hrs hrt hst hEdges

#print axioms core45_nine_four_two_three_direct_binary_cut

end OMA.Erdos1052Z11NineOppositePairBudgetCut
