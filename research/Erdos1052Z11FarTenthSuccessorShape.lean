import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Erdos1052Z11FarSmallBinaryCoreMultipliers
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTenthSuccessorShape

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData
  (farNinePrimeList farTwoFreeMultiplierList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem far_nine_prime_list_floor {d : ℕ} (hd : d ∈ farNinePrimeList) :
    58922351164924629223 ≤ d :=
  ((CoreTree.valid_spec far_nine_prime_tree_valid).2.2 d hd).1

/-- Below the tenth exterior cutoff, a successor of the next exterior minimum
uses free core factors and at most one earlier exterior prime. -/
theorem core45_far_tenth_successor_shape {n b x : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    U ⊆ P \ C →
    (∀ d ∈ U, d ∈ farNinePrimeList) →
    x ∈ P \ (C ∪ U) → (∀ p ∈ P \ (C ∪ U), x ≤ p) → x < 52 * 10 ^ 28 →
    ∃ a j M : ℕ, 1 ≤ a ∧ a ≤ 100 ∧ j ≤ 30 ∧
      x + 1 = 2 ^ a * 11 ^ j * M ∧
      (M ∈ farSmallBinaryCoreMultiplierList b ∨
        ∃ d ∈ U, ∃ k ∈ farTwoFreeMultiplierList, M = d * k) := by
  intro P C hU hCat hx hxMin hxHi
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  let exteriorFloor : ℕ := 58922351164924629223
  let coreFloor : ℕ := 907039141
  have hUFloor (d : ℕ) (hd : d ∈ U) : exteriorFloor ≤ d :=
    far_nine_prime_list_floor (hCat d hd)
  have hUP : U ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hU hd)).1
  have hAllP : C ∪ U ⊆ P := Finset.union_subset hCoreP hUP
  have hAllFree : free b ∪ U ⊆ C ∪ U :=
    Finset.union_subset_union hFree (Finset.Subset.refl U)
  have hAllNoEleven : 11 ∉ free b ∪ U := by
    intro hEleven
    rcases Finset.mem_union.mp hEleven with hFreeMem | hUMem
    · exact hNoEleven hFreeMem
    · exact (by decide : ¬ exteriorFloor ≤ 11) (hUFloor 11 hUMem)
  have hAllCover : ∀ d ∈ C ∪ U,
      d = 5 ∨ d = 61 ∨ d ∈ free b ∪ U ∨ ∃ q ∈ C ∪ U, d ∣ q + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdC | hdU
    · rcases hCover d hdC with hFive | hSixtyOne | hdFree | ⟨q, hq, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdU)))
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxTwo : 2 ≤ x := (hP x hxP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hxMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hxP
    (show x + 1 < 2 * x by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  let D := F ∩ U
  let R := F \ U
  have hRFree : R ⊆ free b := fun d hd =>
    (Finset.mem_union.mp (hF (Finset.mem_sdiff.mp hd).1)).resolve_right (Finset.mem_sdiff.mp hd).2
  have hDProd : exteriorFloor ^ D.card ≤ ∏ d ∈ D, d := by
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' fun d hd => hUFloor d (Finset.mem_inter.mp hd).2
  have hRProd : coreFloor ^ R.card ≤ ∏ f ∈ R, f := by
    rw [← Finset.prod_const (s := R)]
    exact Finset.prod_le_prod' fun f hf => free_lower b hb f (hRFree hf)
  have hSplit : (∏ d ∈ D, d) * (∏ f ∈ R, f) = ∏ d ∈ F, d :=
    Finset.prod_inter_mul_prod_sdiff F U (fun d => d)
  have hShape : x + 1 = 2 ^ a * 11 ^ j * (∏ d ∈ D, d) * (∏ f ∈ R, f) := by
    rw [Nat.mul_assoc, hSplit]
    exact hEq
  have hXBound : x + 1 ≤ 52 * 10 ^ 28 := Nat.succ_le_of_lt hxHi
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ D, d) * (∏ f ∈ R, f) ≤ 52 * 10 ^ 28 :=
    hShape ▸ hXBound
  have hLower {a' j' i k : ℕ} (ha' : a' ≤ a) (hj' : j' ≤ j) (hi : i ≤ D.card)
      (hk : k ≤ R.card) : 2 ^ a' * 11 ^ j' * exteriorFloor ^ i * coreFloor ^ k ≤ 52 * 10 ^ 28 := by
    have hBinary := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha'
    have hEleven := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hj'
    have hDLower := (Nat.pow_le_pow_right (by decide : 0 < exteriorFloor) hi).trans hDProd
    have hRLower := (Nat.pow_le_pow_right (by decide : 0 < coreFloor) hk).trans hRProd
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hBinary hEleven) hDLower) hRLower).trans hBound
  have haHi : a ≤ 100 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide +kernel :
      52 * (10 : ℕ) ^ 28 < 2 ^ 101 * 11 ^ 0 * exteriorFloor ^ 0 * coreFloor ^ 0))
      (hLower hLarge (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  have hjHi : j ≤ 30 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide +kernel :
      52 * (10 : ℕ) ^ 28 < 2 ^ 0 * 11 ^ 31 * exteriorFloor ^ 0 * coreFloor ^ 0))
      (hLower (Nat.zero_le _) hLarge (Nat.zero_le _) (Nat.zero_le _))
  have hDCard : D.card ≤ 1 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide +kernel :
      52 * (10 : ℕ) ^ 28 < 2 ^ 1 * 11 ^ 0 * exteriorFloor ^ 2 * coreFloor ^ 0))
      (hLower ha (Nat.zero_le _) hLarge (Nat.zero_le _))
  have hCases : D.card = 0 ∨ D.card = 1 := by omega
  rcases hCases with hZero | hOne
  · have hRCard : R.card ≤ 3 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        52 * (10 : ℕ) ^ 28 < 2 ^ 1 * 11 ^ 0 * exteriorFloor ^ 0 * coreFloor ^ 4))
        (hLower ha (Nat.zero_le _) (Nat.zero_le _) hLarge)
    rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty, mul_one] at hShape
    have hTwo : 2 ≤ (2 : ℕ) ^ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hMCap : 2 * (∏ f ∈ R, f) ≤ 10 ^ 45 := by
      have hFactor := Nat.mul_le_mul_right (∏ f ∈ R, f) (Nat.mul_le_mul hTwo hEleven)
      rw [Nat.mul_one, ← hShape] at hFactor
      exact hFactor.trans (hXBound.trans (by decide +kernel))
    exact ⟨a, j, ∏ f ∈ R, f, ha, haHi, hjHi, hShape,
      Or.inl (far_small_binary_core_multiplier_mem hb hRFree (hRCard.trans (by decide)) hMCap)⟩
  · have hRCard : R.card ≤ 1 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        52 * (10 : ℕ) ^ 28 < 2 ^ 1 * 11 ^ 0 * exteriorFloor ^ 1 * coreFloor ^ 2))
        (hLower ha (Nat.zero_le _) hOne.ge hLarge)
    obtain ⟨d, hSingle⟩ := Finset.card_eq_one.mp hOne
    have hdD : d ∈ D := hSingle.symm ▸ Finset.mem_singleton_self d
    have hdU := (Finset.mem_inter.mp hdD).2
    rw [hSingle, Finset.prod_singleton] at hShape
    exact ⟨a, j, d * (∏ f ∈ R, f), ha, haHi, hjHi,
      by simpa only [Nat.mul_assoc] using hShape,
      Or.inr ⟨d, hdU, ∏ f ∈ R, f, far_two_free_multiplier_mem hb hRFree (hRCard.trans (by decide)), rfl⟩⟩

#print axioms far_nine_prime_list_floor
#print axioms core45_far_tenth_successor_shape

end OMA.Erdos1052Z11FarTenthSuccessorShape
