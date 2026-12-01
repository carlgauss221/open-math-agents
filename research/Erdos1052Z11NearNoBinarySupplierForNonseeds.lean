import Erdos1052Z11NearTwoSeedCountCasesAtEighteen
import Erdos1052Z11NearTwoNonseedElevenSupplyCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNoBinarySupplierForNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenNonseedWeight (core45_near_single_nonseed_has_eleven_supplier)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearEighteenSeedSupport (core45_near_support_and_binary_budget_at_eighteen)
open OMA.Erdos1052Z11NearTwoSeedCountCasesAtEighteen (core45_near_two_seed_count_cases_at_eighteen)
open OMA.Erdos1052Z11NearTwoNonseedElevenSupplyCases (core45_near_two_nonseed_eleven_supply_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

/-- Each large nonseed already has its unique supplier among eleven factors or other nonseeds. -/
theorem core45_near_no_binary_supplier_for_nonseeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → ∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1 := by
  intro P T G m e B N hCount
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  obtain ⟨_, hG, _, _, hYProd, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change G.card = 7 at hG
  change (∏ p ∈ E, p) = Y at hYProd
  obtain ⟨_, _, hCases⟩ :=
    core45_near_two_seed_count_cases_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change (N.card = 1 ∧ E.card = 2) ∨ (N.card = 2 ∧ E.card = 1) at hCases
  have hSupplier : ∀ r ∈ N, ∃ y ∈ E ∪ N, r ∣ y + 1 := by
    rcases hCases with ⟨hOne, _⟩ | ⟨hTwo, hElevenOne⟩
    · obtain ⟨r, hr, _, y, hy, _, hySupply⟩ :=
        core45_near_single_nonseed_has_eleven_supplier h hS hm4 he4 hb hCore hc hcD hCount hG hOne
      change r ∈ N at hr
      change y ∈ E at hy
      have hSingle : N = {r} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) (by simp [hOne])).symm
      intro u hu
      have hEq : u = r := Finset.mem_singleton.mp (hSingle ▸ hu)
      exact ⟨y, Finset.mem_union_left _ hy, hEq.symm ▸ hySupply⟩
    · obtain ⟨r, s, _, hPair, _, _, hsSupply, hrCases⟩ :=
        core45_near_two_nonseed_eleven_supply_cases h hS hm4 he4 hb hCore hc hcD
          hCount hTwo hElevenOne
      change N = {r, s} at hPair
      change s ∣ Y + 1 at hsSupply
      change r ∣ Y + 1 ∨ (r + 1 ≤ s ∧ r ∣ s + 1 ∧ ¬ r ∣ Y + 1) at hrCases
      obtain ⟨y, hSingle⟩ := Finset.card_eq_one.mp hElevenOne
      have hy : y ∈ E := hSingle.symm ▸ Finset.mem_singleton_self y
      rw [hSingle, Finset.prod_singleton] at hYProd
      have hYE : Y ∈ E := hYProd ▸ hy
      have hs : s ∈ N := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
      intro u hu
      have huCases : u = r ∨ u = s := by
        simpa only [hPair, Finset.mem_insert, Finset.mem_singleton] using hu
      rcases huCases with rfl | rfl
      · rcases hrCases with hDirect | ⟨_, hChain, _⟩
        · exact ⟨Y, Finset.mem_union_left _ hYE, hDirect⟩
        · exact ⟨s, Finset.mem_union_right _ hs, hChain⟩
      · exact ⟨Y, Finset.mem_union_left _ hYE, hsSupply⟩
  obtain ⟨_, hBE, hBN, _⟩ :=
    core45_near_support_and_binary_budget_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hDisjoint : Disjoint B (E ∪ N) := Finset.disjoint_union_right.mpr ⟨hBE, hBN⟩
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  intro p hp r hr hrDvd
  obtain ⟨y, hy, hySupply⟩ := hSupplier r hr
  have hpP : p ∈ P := hGP (Finset.mem_of_mem_filter _ hp)
  have hrP : r ∈ P := hGP (Finset.mem_of_mem_filter _ hr)
  have hyG : y ∈ G := by
    rcases Finset.mem_union.mp hy with hyE | hyN
    · exact Finset.mem_of_mem_filter _ hyE
    · exact Finset.mem_of_mem_filter _ hyN
  have hEq := hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
    p hpP y (hGP hyG) hrDvd hySupply
  exact (Finset.disjoint_left.mp hDisjoint hp) (hEq.symm ▸ hy)

#print axioms core45_near_no_binary_supplier_for_nonseeds

end OMA.Erdos1052Z11NearNoBinarySupplierForNonseeds
