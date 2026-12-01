import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45TwentyNoLargeEleven
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FourLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45BinaryAtTwenty
open OMA.Erdos1052Z11Core45NonseedAtTwenty
open OMA.Erdos1052Z11Core45TwentyNoLargeEleven
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- With twenty exterior primes or fewer, at least four are large.
If exactly four are large, their seed counts are two, one, and one. -/
theorem core45_four_large_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → 4 ≤ G.card ∧ (G.card = 4 → B.card = 2 ∧ E.card = 1 ∧ N.card = 1) := by
  intro P T G m e B E N hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition (fun p hp => (hP p (hGP hp)).1) hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hGCard : G.card = B.card + E.card + N.card := by
    rw [← Finset.card_union_of_disjoint hBE, ← Finset.card_union_of_disjoint hBEN, ← hPart]
  obtain ⟨hBOne, hBTwo⟩ := core45_binary_support_at_twenty h hS hm4 he4 hb hCore hCount
  change 1 ≤ B.card at hBOne
  change 3 ≤ G.card → 2 ≤ B.card at hBTwo
  obtain ⟨hNNonempty, hNOne⟩ := core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount
  have hNPos : 1 ≤ N.card := Finset.card_pos.mpr hNNonempty
  have hEPosOfOne (hOne : N.card = 1) : 1 ≤ E.card :=
    Finset.card_pos.mpr (hNOne hOne).1
  have hFour : 4 ≤ G.card := by
    by_contra! hFew
    by_cases hThree : 3 ≤ G.card
    · have hB := hBTwo hThree
      have hE := hEPosOfOne (by omega)
      omega
    · have hE := hEPosOfOne (by omega)
      omega
  refine ⟨hFour, fun hG => ?_⟩
  have hBLo := hBTwo (by omega : 3 ≤ G.card)
  have hEPos : 1 ≤ E.card := by
    by_contra! hE
    have hE0 : E.card = 0 := by omega
    have hNNotOne : N.card ≠ 1 := fun hOne => (by omega : ¬ 1 ≤ E.card) (hEPosOfOne hOne)
    have hN2 : N.card = 2 := by omega
    have hB2 : B.card = 2 := by omega
    have hEEmpty : E = ∅ := Finset.card_eq_zero.mp hE0
    have hPartBN : G = B ∪ N := by rw [hPart, hEEmpty, Finset.union_empty]
    have hSmall := (core45_twenty_small_binary_budget_without_large_eleven
      h hS hm4 he4 hb hCore hCount hG hE0).2
    have hSplit : T = S ∪ G := by
      ext p
      simp only [S, G, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hp => (le_or_gt p (10 ^ 45)).elim (fun h => Or.inl ⟨hp, h⟩)
        (fun h => Or.inr ⟨hp, h⟩), fun hp => hp.elim And.left And.left⟩
    have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hp hq =>
      (Finset.mem_filter.mp hq).2.not_ge (Finset.mem_filter.mp hp).2
    have hRaw (p : ℕ) (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    change m % 4 = 2 at hm4
    have hBWeight (p : ℕ) (hp : p ∈ B) : w p = 1 := by
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP (Finset.mem_of_mem_filter _ hp))
      exact binary_weight_of_even_seed (a := 2) (j := m) hpPrime hpTwo (by omega) (hRaw p hp)
    have hBSum : (∑ p ∈ B, w p) = 2 := calc
      _ = ∑ _p ∈ B, (1 : ℕ) := Finset.sum_congr rfl hBWeight
      _ = _ := by simp [hB2]
    have hVal : m = (∑ p ∈ T, w p) + 379 :=
      exterior_binary_weight hP hBalance hm4 he4 hb hCP
    rw [hSplit, Finset.sum_union hSG, hPartBN, Finset.sum_union hBN, hBSum] at hVal
    change m = (∑ p ∈ S, w p) + (2 + ∑ p ∈ N, w p) + 379 at hVal
    change (∑ p ∈ S, w p) ≤ 1059 at hSmall
    have hmLo : 5006 ≤ m :=
      (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
    obtain ⟨hPrimeG, hNext, hNoBinary, hCap⟩ :=
      core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore (by omega)
    have hChainImpossible (r s : ℕ) (hrs : r ≠ s) (hPair : N = {r, s})
        (hHeavy : m / 3 ≤ w r) : False := by
      have hSum : m ≤ 1440 + w r + w s := by
        rw [hPair, Finset.sum_pair hrs] at hVal
        omega
      have hrN : r ∈ N := hPair.symm ▸ Finset.mem_insert_self _ _
      have hsN : s ∈ N := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
      obtain ⟨p, hpG, hpAfter, hrDvd⟩ := hNext r hrN
      have hpNotB : p ∉ B := fun hpB => hNoBinary r hrN hHeavy p hpG hrDvd (hRaw p hpB)
      have hpN : p ∈ N := (Finset.mem_union.mp (hPartBN ▸ hpG)).resolve_left hpNotB
      have hpEq : p = s := by
        rcases Finset.mem_insert.mp (hPair ▸ hpN) with hEq | hEq
        · omega
        · exact Finset.mem_singleton.mp hEq
      subst p
      obtain ⟨q, hqG, hqAfter, _⟩ := hNext s hsN
      have hqNotN : q ∉ N := by
        intro hqN
        rcases Finset.mem_insert.mp (hPair ▸ hqN) with hEq | hEq
        · omega
        · have := Finset.mem_singleton.mp hEq
          omega
      have hqB : q ∈ B := (Finset.mem_union.mp (hPartBN ▸ hqG)).resolve_right hqNotN
      have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
      have hrPrime := hPrimeG r hrG
      have hGt := two_nonseed_chain_exceeds_bounds (k := m / 2 + 1) hrPrime.1 hrPrime.2
        hrDvd hqAfter (by change m / 2 + 1 + 1 < w r + w s; omega)
      exact hGt.not_ge (hCap q hqG (hRaw q hqB))
    obtain ⟨r, s, hrs, hPair⟩ := Finset.card_eq_two.mp hN2
    rw [hPair, Finset.sum_pair hrs] at hVal
    by_cases hr : m / 3 ≤ w r
    · exact hChainImpossible r s hrs hPair hr
    · exact hChainImpossible s r hrs.symm (hPair.trans (Finset.pair_comm _ _)) (by omega)
  exact ⟨by omega, by omega, by omega⟩

#print axioms core45_four_large_at_twenty

end OMA.Erdos1052Z11Core45FourLargeAtTwenty
