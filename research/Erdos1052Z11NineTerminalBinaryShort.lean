import Erdos1052Z11NineBinaryChainClose
import Erdos1052Z11NineTerminalBinaryCofactorData
import Erdos1052Z11NineTerminalBinaryTopology
import Erdos1052Z11NineTerminalBinaryHighArithmetic
import Erdos1052Z11NineTerminalBinarySophieGap
import Erdos1052Z11NineFourUniqueSupplierWindow59999

namespace OMA.Erdos1052Z11NineTerminalBinaryShort

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineFourUniqueSupplierShortCut (core45_nine_four_unique_supplier_m_lt_8314)
open OMA.Erdos1052Z11NineFourUniqueSupplierWindow59999
  (core45_nine_four_unique_supplier_binary_floor_59999)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineSophieSingletonChainData (core45_nine_sophie_singleton_of_unique_supplier)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineTerminalBinaryCofactorData (core45_nine_terminal_binary_cofactor_data)
open OMA.Erdos1052Z11NineTerminalBinaryTopology (core45_nine_single_binary_child_of_eleven_third)
open OMA.Erdos1052Z11NineTerminalBinaryHighArithmetic (terminal_binary_sophie_high_impossible)
open OMA.Erdos1052Z11NineTerminalBinarySophieGap (nine_terminal_binary_sophie_gap_512)
open OMA.Erdos1052Z11NineBinaryChainClose (core45_nine_four_two_three_without_binary_chain)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 23000000

/-- A sole binary supplier with a terminal child can occur only in the
short Sophie window. -/
theorem core45_nine_unique_terminal_binary_child_m_lt_8314 {n b x s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → x ∈ B →
    C x = {s} → C s = ∅ → (∀ p ∈ B, p ≠ x → C p = ∅) → m < 8314 := by
  intro P T G m B C hCount hNine hFourB hxB hCx hCs hOther
  by_cases hmMid : m < 19646
  · exact core45_nine_four_unique_supplier_m_lt_8314 h hS hm4 he4 hb hCore hCount hNine
      hFourB hmMid hxB hOther
  have hmLo : 120002 ≤ m := core45_nine_four_unique_supplier_binary_floor_59999
    h hS hm4 he4 hb hCore hCount hNine hFourB (by omega) hxB hOther
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  let u := m / 2
  change m % 4 = 2 at hm4
  have huLo : 60001 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨sign, hxBlock, _, hj⟩ := core45_nine_sophie_singleton_of_unique_supplier
    h hS hm4 he4 hb hCore hCount hNine hFourB (by omega) hxB hOther
  change (if sign then plusBlock u else minusBlock u) = x at hxBlock
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale huOdd sign
  rw [hxBlock] at hScale
  obtain ⟨A, F, hA, hF, hCap, hxShape, hsShape⟩ :=
    core45_nine_terminal_binary_cofactor_data h hS hm4 he4 hb hCore hCount hNine hxB hCx hCs
  have hGap := nine_terminal_binary_sophie_gap_512 huLo huHi huOdd sign
  exact False.elim (terminal_binary_sophie_high_impossible huLo sign hc hScale hxShape hsShape
    hj hA hF hCap hGap)

#print axioms core45_nine_unique_terminal_binary_child_m_lt_8314

/-- The nine-large profile has one uniform binary cap, with a smaller
cap when the third edge does not originate in the binary seed. -/
theorem core45_nine_four_two_three_short_topology {n b : ℕ}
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
      m ≤ 8678 ∧
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ a ≠ x ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E ∨ a = r) ∧
        (∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅)) ∧
        (a ∉ B → m < 8314) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
      haG, htBefore, hKind, hEdges, hDirectCut⟩ :=
    core45_nine_four_two_three_without_binary_chain h hS hm4 he4 hb hCore hCount hNine
  have hShort (hNonbinary : a ∉ B) : m < 8314 := by
    obtain ⟨hCx, hCs, hOther⟩ := core45_nine_single_binary_child_of_eleven_third
      h hS hm4 he4 hb hCore hxB hESet hNSet hrs (hKind.resolve_left hNonbinary) hEdges
    exact core45_nine_unique_terminal_binary_child_m_lt_8314 h hS hm4 he4 hb hCore
      hCount hNine hFourB hxB hCx hCs hOther
  have hCap : m ≤ 8678 := by
    by_cases haB : a ∈ B
    · exact hDirectCut haB
    · exact (hShort haB).le.trans (by decide)
  exact ⟨hCap, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, hax,
    haG, htBefore, hKind, hEdges, hShort⟩

#print axioms core45_nine_four_two_three_short_topology

end OMA.Erdos1052Z11NineTerminalBinaryShort
