import Erdos1052Z11NineFourTwoThreeSuccessorTopology
import Erdos1052Z11NineFourTwoThreeBinaryChildCut
import Erdos1052Z11NineFourUniqueSupplierShortCut

namespace OMA.Erdos1052Z11NineFourTwoThreeTopologyAndCuts

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NineFourTwoThreeSuccessorTopology
  (core45_nine_four_two_three_successor_topology)
open OMA.Erdos1052Z11NineFourTwoThreeBinaryChildCut
  (core45_nine_four_two_three_binary_third_m_lt_16986)
open OMA.Erdos1052Z11NineFourUniqueSupplierShortCut (core45_nine_four_unique_supplier_m_lt_8314)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 21000000

/-- The remaining allocation has three specified successor edges. Two
binary children give the high cutoff, and a shared supplier gives the short cutoff. -/
theorem core45_nine_four_two_three_topology_and_cuts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 →
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E ∨ a = r ∨ a = s) ∧
        (∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅)) ∧
        (a ∈ B → m < 16986) ∧ (a = x → m < 8314) := by
  intro P T G m e X Y B E N C hCount hNine
  obtain ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, haG,
      htBefore, hKind, hEdges⟩ := core45_nine_four_two_three_successor_topology
    h hS hm4 he4 hb hCore hCount hNine
  change x ∈ B at hxB
  change E = {y, z} at hESet
  change ∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
    (if p = a then {t} else ∅) at hEdges
  have hCut (haB : a ∈ B) : m < 16986 :=
    core45_nine_four_two_three_binary_third_m_lt_16986 h hS hm4 he4 hb hCore hCount hNine
      hxB haB hESet hyz hNSet hrs hrt hst hEdges
  refine ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst, haG,
    htBefore, hKind, hEdges, hCut, ?_⟩
  intro haEq
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hOther (p : ℕ) (hpB : p ∈ B) (hpx : p ≠ x) : C p = ∅ := by
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
    have hpy : p ≠ y := by
      intro heq
      have hpY : p ∣ Y := heq.symm ▸ (Finset.mem_filter.mp hyE).2
      have hDvd := Nat.dvd_gcd hpX hpY
      rw [show X.gcd Y = 1 from hCoprime] at hDvd
      have hpLarge := (Finset.mem_filter.mp hpG).2
      have hpOne := Nat.dvd_one.mp hDvd
      omega
    have hpa : p ≠ a := by simpa only [haEq] using hpx
    simpa only [if_neg hpx, if_neg hpy, if_neg hpa, Finset.empty_union] using hEdges p hpG
  exact core45_nine_four_unique_supplier_m_lt_8314 h hS hm4 he4 hb hCore hCount hNine
    hFourB ((hCut (haEq.symm ▸ hxB)).trans (by decide)) hxB hOther

#print axioms core45_nine_four_two_three_topology_and_cuts

end OMA.Erdos1052Z11NineFourTwoThreeTopologyAndCuts
