import Erdos1052Z11SophieBudgetFromSupports
import Erdos1052Z11BinarySuccessorFreeSupport
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeSeedSuccessorSupportBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SophieSourceBudget (core45_free_product_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData
open private ordinary_product_budget from Erdos1052Z11SophieBudgetFromSupports

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

/-- The ordinary factors used by the three seed successors and the small
seed supports are disjoint. Their joint product fits in the free core and
small exterior product budget. -/
theorem core45_three_seed_successor_support_budget
    {n b p1 p2 y q1 q2 r j1 j2 j3 cap : ℕ} {D1 D2 D3 : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let L := S.filter (fun x => x ∣ X)
    let J := S.filter (fun x => x ∣ Y)
    let B := G.filter (fun x => x ∣ X)
    let E := G.filter (fun x => x ∣ Y)
    p1 ∈ B → p2 ∈ B → y ∈ E → p1 ≠ p2 →
      D1 ⊆ free b ∪ S → p1 + 1 = q1 * (2 * 11 ^ j1 * ∏ x ∈ D1, x) →
      D2 ⊆ free b ∪ S → p2 + 1 = q2 * (2 * 11 ^ j2 * ∏ x ∈ D2, x) →
      D3 ⊆ free b ∪ S → (y + 1 = 2 * 11 ^ j3 * r * ∏ x ∈ D3, x) →
      (∏ x ∈ S, x) ≤ 10 ^ cap →
      Disjoint D1 D2 ∧ Disjoint D1 D3 ∧ Disjoint D2 D3 ∧
        Disjoint (D1 ∪ (D2 ∪ D3)) (L ∪ J) ∧
        (∏ x ∈ L, x) * (∏ x ∈ J, x) * (∏ x ∈ D1, x) * (∏ x ∈ D2, x) * (∏ x ∈ D3, x) ≤
          10 ^ (192 + cap) := by
  intro P T S G m e X Y L J B E hp1B hp2B hyE hp12 hD1 hShape1 hD2 hShape2 hD3 hShape3 hSProd
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFree := (free_data b hb).1
  have hOrdP : free b ∪ S ⊆ P := Finset.union_subset (hFree.trans hCP) hSP
  have hOrdPos (x : ℕ) (hx : x ∈ free b ∪ S) : 0 < x := (hP x (hOrdP hx)).1.pos
  have hFS : Disjoint (free b) S := Finset.disjoint_left.mpr fun x hxF hxS =>
    (Finset.mem_sdiff.mp (hST hxS)).2 (hFree hxF)
  have hp1P := hGP (Finset.mem_of_mem_filter _ hp1B)
  have hp2P := hGP (Finset.mem_of_mem_filter _ hp2B)
  have hyP := hGP (Finset.mem_of_mem_filter _ hyE)
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hSeedDisjoint (A : Finset ℕ) (hAP : A ⊆ P) :
      Disjoint (A.filter (fun x => x ∣ X)) (A.filter (fun x => x ∣ Y)) :=
    Finset.disjoint_left.mpr fun x hxX hxY => by
      obtain ⟨hxA, hxDvdX⟩ := Finset.mem_filter.mp hxX
      have hOne := Nat.dvd_gcd hxDvdX (Finset.mem_filter.mp hxY).2
      rw [hCoprime.gcd_eq_one] at hOne
      exact (hP x (hAP hxA)).1.ne_one (Nat.dvd_one.mp hOne)
  have hBE : Disjoint B E := hSeedDisjoint G hGP
  have hLJ : Disjoint L J := hSeedDisjoint S hSP
  have hp1y : p1 ≠ y := fun hEq => Finset.disjoint_left.mp hBE hp1B (hEq.symm ▸ hyE)
  have hp2y : p2 ≠ y := fun hEq => Finset.disjoint_left.mp hBE hp2B (hEq.symm ▸ hyE)
  have hDiv1 (x : ℕ) (hx : x ∈ D1) : x ∣ p1 + 1 := by
    rw [hShape1]
    exact ((Finset.dvd_prod_of_mem (fun z => z) hx).mul_left (2 * 11 ^ j1)).mul_left q1
  have hDiv2 (x : ℕ) (hx : x ∈ D2) : x ∣ p2 + 1 := by
    rw [hShape2]
    exact ((Finset.dvd_prod_of_mem (fun z => z) hx).mul_left (2 * 11 ^ j2)).mul_left q2
  have hDiv3 (x : ℕ) (hx : x ∈ D3) : x ∣ y + 1 := by
    rw [hShape3]
    exact (Finset.dvd_prod_of_mem (fun z => z) hx).mul_left (2 * 11 ^ j3 * r)
  have hDisjoint {u v : ℕ} {A D : Finset ℕ} (huP : u ∈ P) (hvP : v ∈ P) (huv : u ≠ v)
      (hA : A ⊆ free b ∪ S) (hAdiv : ∀ x ∈ A, x ∣ u + 1)
      (hDdiv : ∀ x ∈ D, x ∣ v + 1) : Disjoint A D :=
    Finset.disjoint_left.mpr fun x hxA hxD => by
      have hxP := hOrdP (hA hxA)
      obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
      exact huv (hUnique x hxPrime hxTwo (Finset.mem_filter.mp hxP).2
        u huP v hvP (hAdiv x hxA) (hDdiv x hxD))
  have hD12 : Disjoint D1 D2 := hDisjoint hp1P hp2P hp12 hD1 hDiv1 hDiv2
  have hD13 : Disjoint D1 D3 := hDisjoint hp1P hyP hp1y hD1 hDiv1 hDiv3
  have hD23 : Disjoint D2 D3 := hDisjoint hp2P hyP hp2y hD2 hDiv2 hDiv3
  have hDAll : D1 ∪ (D2 ∪ D3) ⊆ free b ∪ S :=
    Finset.union_subset hD1 (Finset.union_subset hD2 hD3)
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hNoSeeds : Disjoint (D1 ∪ (D2 ∪ D3)) (L ∪ J) := Finset.disjoint_left.mpr fun x hx hxLJ => by
    have hxP := hOrdP (hDAll hx)
    obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
    have hx11 := (Finset.mem_filter.mp hxP).2
    obtain ⟨u, huP, hxDiv⟩ : ∃ u ∈ P, x ∣ u + 1 := by
      rcases Finset.mem_union.mp hx with hx1 | hx23
      · exact ⟨p1, hp1P, hDiv1 x hx1⟩
      rcases Finset.mem_union.mp hx23 with hx2 | hx3
      · exact ⟨p2, hp2P, hDiv2 x hx2⟩
      · exact ⟨y, hyP, hDiv3 x hx3⟩
    rcases Finset.mem_union.mp hxLJ with hxL | hxJ
    · have hxRaw := (Finset.mem_filter.mp hxL).2.trans
        (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      exact hNoBinary x hxPrime hxTwo hx11 hxRaw u huP hxDiv
    · have hxRaw := (Finset.mem_filter.mp hxJ).2.trans (Nat.div_dvd_of_dvd h122)
      exact hNoEleven x hxPrime hxTwo hx11 hxRaw u huP hxDiv
  have hR : D1 ∪ (D2 ∪ D3) ⊆ free b ∪ (S \ (L ∪ J)) := by
    intro x hx
    rcases Finset.mem_union.mp (hDAll hx) with hxFree | hxS
    · exact Finset.mem_union_left _ hxFree
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨hxS, Finset.disjoint_left.mp hNoSeeds hx⟩)
  have hBudget := ordinary_product_budget hOrdPos hFS
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLJ hR
  have hD123 : Disjoint D1 (D2 ∪ D3) := Finset.disjoint_union_right.mpr ⟨hD12, hD13⟩
  rw [Finset.prod_union hD123, Finset.prod_union hD23] at hBudget
  refine ⟨hD12, hD13, hD23, hNoSeeds, ?_⟩
  calc
    _ = ((∏ x ∈ D1, x) * ((∏ x ∈ D2, x) * ∏ x ∈ D3, x)) * (∏ x ∈ L, x) * (∏ x ∈ J, x) := by
      ac_rfl
    _ ≤ (∏ x ∈ free b, x) * ∏ x ∈ S, x := hBudget
    _ ≤ 10 ^ 192 * 10 ^ cap := Nat.mul_le_mul (core45_free_product_le b hb) hSProd
    _ = 10 ^ (192 + cap) := (pow_add (10 : ℕ) 192 cap).symm

#print axioms core45_three_seed_successor_support_budget

end OMA.Erdos1052Z11ThreeSeedSuccessorSupportBudget
