import Erdos1052Z11NineTwoNonseedsBothSupplied
import Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11BinarySuccessorFreeSupport
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedLowBinaryFactorCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoNonseedsBothSupplied (core45_nine_two_nonseeds_both_supplied_by_single_eleven)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SophieSourceBudget (core45_free_product_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 1000

/-- The binary successor cofactor budget when the eleven seed supplies both large nonseeds. -/
theorem core45_nine_two_nonseed_binary_successor_cofactor {n b p : ℕ}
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
    let S := T.filter (fun q => q ≤ 10 ^ 45)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 → p ∈ B →
      ∃ j : ℕ, j ≤ padicValNat 11 (p + 1) ∧ ∃ D ⊆ free b ∪ S,
        p + 1 = 2 * 11 ^ j * (∏ q ∈ D, q) ∧ (∏ q ∈ D, q) ≤ 10 ^ 508 ∧
          ((∀ c ∈ closePrimes, ¬ c ∣ n) → (∏ q ∈ D, q) ≤ 10 ^ 487) := by
  intro P T G m e X Y B E N S hCount hNine hOne hTwo hp
  obtain ⟨hPrime, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpP : p ∈ P := hGP (Finset.mem_of_mem_filter _ hp)
  have hYProd : (∏ q ∈ E, q) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hYE : Y ∈ E := hYProd ▸ hyE
  have hYP : Y ∈ P := hGP (Finset.mem_of_mem_filter _ hYE)
  have hYne : Y ≠ p := by
    intro hEq
    have hpE : p ∈ E := hEq ▸ hYE
    have hpX : p ∣ X := (Finset.mem_filter.mp hp).2
    have hpY : p ∣ Y := (Finset.mem_filter.mp hpE).2
    have hCoprime : Nat.gcd X Y = 1 :=
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    exact (hPrime p hpP).1.not_dvd_one (hCoprime ▸ Nat.dvd_gcd hpX hpY)
  have hSupplied : N.filter (fun q => q ∣ Y + 1) = N :=
    core45_nine_two_nonseeds_both_supplied_by_single_eleven h hS hm4 he4 hb hCore
      hCount hNine hOne hTwo
  have hNoLarge : ∀ q ∈ G, ¬ q ∣ p + 1 := by
    intro q hqG hqDvd
    have hqP : q ∈ P := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    have hqEleven := (Finset.mem_filter.mp hqP).2
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
      fun hd => hNoBinary q hqPrime hqTwo hqEleven hd p hpP hqDvd,
      fun hd => hNoEleven q hqPrime hqTwo hqEleven hd p hpP hqDvd⟩
    have hqY : q ∣ Y + 1 :=
      (Finset.mem_filter.mp (hSupplied.symm ▸ hqN : q ∈ N.filter (fun q => q ∣ Y + 1))).2
    exact hYne (hUnique q hqPrime hqTwo hqEleven Y hYP p hpP hqY hqDvd)
  obtain ⟨j, hj, D, hD, hShape⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp hNoLarge
  have hFreeCore := (free_data b hb).1
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset (hFreeCore.trans hCoreP) hSP
  have hDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun q hqFree hqSmall =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hqSmall)).2 (hFreeCore hqFree)
  have hCofactor {a : ℕ} (hSmall : (∏ q ∈ S, q) ≤ 10 ^ a) : (∏ q ∈ D, q) ≤ 10 ^ (192 + a) := calc
    _ ≤ ∏ q ∈ free b ∪ S, q :=
      Finset.prod_le_prod_of_subset_of_one_le' hD (fun q hq _ => (hPrime q (hFreeSmall hq)).1.pos)
    _ = (∏ q ∈ free b, q) * ∏ q ∈ S, q := Finset.prod_union hDisjoint
    _ ≤ 10 ^ 192 * 10 ^ a := Nat.mul_le_mul (core45_free_product_le b hb) hSmall
    _ = _ := (pow_add 10 192 a).symm
  obtain ⟨_, _, _, hSmall, hFar⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change (∏ q ∈ S, q) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSmall
  refine ⟨j, hj, D, hD, hShape, hCofactor (a := 316) hSmall, ?_⟩
  intro hAbsent
  have hFarSmall := hFar hAbsent
  change (∏ q ∈ S, q) ≤ 10 ^ (45 * (10 - G.card) + 250) at hFarSmall
  rw [hNine] at hFarSmall
  exact hCofactor (a := 295) hFarSmall

/-- A binary factor with low eleven successor valuation satisfies the cofactor size cut. -/
theorem core45_nine_two_nonseed_low_binary_factor_cut {n b p : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 → p ∈ B →
      padicValNat 11 (p + 1) ≤ 3 →
        p < 10 ^ 512 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → p < 10 ^ 491) := by
  intro P T G m e X Y B E N hCount hNine hOne hTwo hp hValuation
  obtain ⟨j, hj, D, _, hShape, hNear, hFar⟩ :=
    core45_nine_two_nonseed_binary_successor_cofactor h hS hm4 he4 hb hCore
      hCount hNine hOne hTwo hp
  have hjPow : (11 : ℕ) ^ j ≤ 11 ^ 3 := Nat.pow_le_pow_right (by decide) (hj.trans hValuation)
  have hCut {a : ℕ} (hCofactor : (∏ q ∈ D, q) ≤ 10 ^ a) : p < 10 ^ (a + 4) := calc
    _ < p + 1 := Nat.lt_succ_self p
    _ = 2 * 11 ^ j * ∏ q ∈ D, q := hShape
    _ ≤ 2 * 11 ^ 3 * 10 ^ a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hjPow) hCofactor
    _ < 10 ^ 4 * 10 ^ a :=
      Nat.mul_lt_mul_of_pos_right (by decide : (2 : ℕ) * 11 ^ 3 < 10 ^ 4) (Nat.pow_pos (by decide))
    _ = _ := by rw [Nat.mul_comm (10 ^ 4) (10 ^ a), ← pow_add]
  exact ⟨hCut (a := 508) hNear, fun hAbsent => hCut (a := 487) (hFar hAbsent)⟩

#print axioms core45_nine_two_nonseed_binary_successor_cofactor
#print axioms core45_nine_two_nonseed_low_binary_factor_cut

end OMA.Erdos1052Z11NineTwoNonseedLowBinaryFactorCut
