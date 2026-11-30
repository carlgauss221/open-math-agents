import Erdos1052Z11NearExactTwelveSeventhSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512

/-- The eighth successor is supported by the enlarged core, one earlier
exterior prime, or a mixed term with one earlier prime and one small available factor. -/
theorem near_exact_twelve_eighth_successor_shape {m e b c w : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hw : w ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hwMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), w ≤ q)
    (hwHi : w < 201 * 10 ^ 29) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 103 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 38 ∧ j ≤ 10 ∧ d ∈ U ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ U ∧ f ∈ availableFactors b c ∧
      f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f) := by
  let D := insert c (coreWith2179742219647188991 b)
  let S := availableFactors b c
  obtain ⟨_, hFree, hNoEleven, hCover, hFloor⟩ := available_factors_data hb hc
  have hUP : U ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hU hd)).1
  have hAllP : D ∪ U ⊆ P := Finset.union_subset hD hUP
  have hAllFree : S ∪ U ⊆ D ∪ U := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdU
    · exact Finset.mem_union_left _ (hFree hdS)
    · exact Finset.mem_union_right _ hdU
  have hAllNoEleven : 11 ∉ S ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with hS | hU
    · exact hNoEleven hS
    · have := hUFloor 11 hU
      omega
  have hAllCover : ∀ d ∈ D ∪ U,
      d = 5 ∨ d = 61 ∨ d ∈ S ∪ U ∨ ∃ q ∈ D ∪ U, d ∣ q + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdD | hdU
    · rcases hCover d hdD with hFive | hSixtyOne | hdS | ⟨q, hq, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdS)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdU)))
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  have hwTwo := (hP w hwP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hwMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hwP (show w + 1 < 2 * w by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hwP hwOut hFactors
  have hProdPos : 0 < ∏ d ∈ F, d := Finset.prod_pos fun d hd => (hP d (hAllP (hAllFree (hF hd)))).1.pos
  have hFFloor (d : ℕ) (hd : d ∈ F) : 907039141 ≤ d := by
    rcases Finset.mem_union.mp (hF hd) with hdS | hdU
    · exact hFloor d hdS
    · exact (by decide : 907039141 ≤ 41000000000000000000).trans (hUFloor d hdU)
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ (201 * 10 ^ 29) := hEq ▸ Nat.succ_le_of_lt hwHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * (∏ d ∈ F, d) ≤ (201 * 10 ^ 29) :=
    (Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  have hProdFloor (G : Finset ℕ) (hG : G ⊆ F) :
      (907039141 : ℕ) ^ G.card ≤ ∏ d ∈ G, d := by
    rw [← Finset.prod_const (s := G)]
    exact Finset.prod_le_prod' fun d hd => hFFloor d (hG hd)
  by_cases hEarlier : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hEarlier
    have hdFloor := hUFloor d hdU
    let G := F.erase d
    have hGSub : G ⊆ F := Finset.erase_subset _ _
    have hProdSplit : d * (∏ f ∈ G, f) = ∏ f ∈ F, f :=
      Finset.mul_prod_erase F (fun f => f) hdF
    have hRestBound : 2 * d * (∏ f ∈ G, f) ≤ 201 * 10 ^ 29 := by
      rwa [mul_assoc, hProdSplit]
    have hRestCard : G.card ≤ 1 := by
      by_contra! hLarge
      have hPower : (907039141 : ℕ) ^ 2 ≤ 907039141 ^ G.card :=
        Nat.pow_le_pow_right (by decide) hLarge
      have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor)
        (hPower.trans (hProdFloor G hGSub))
      exact (not_le_of_gt (by decide +kernel :
        201 * 10 ^ 29 < 2 * 41000000000000000000 * (907039141 : ℕ) ^ 2))
        (hLower.trans hRestBound)
    by_cases hEmpty : G = ∅
    · rw [hEmpty, Finset.prod_empty, mul_one] at hProdSplit
      rw [← hProdSplit] at hEq hBound
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 38) (jMax := 10)
        ha hdFloor hBound (by decide +kernel) (by decide +kernel)
      exact Or.inr (Or.inl ⟨a, j, d, ha, haMax, hjMax, hdU, hEq⟩)
    · let hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨f, hG⟩ := Finset.card_eq_one.mp (hRestCard.antisymm (Finset.card_pos.mpr hNonempty))
      have hfF : f ∈ F := hGSub (hG.symm ▸ Finset.mem_singleton_self f)
      rw [hG, Finset.prod_singleton] at hProdSplit hRestBound
      have hfS : f ∈ S := by
        refine (Finset.mem_union.mp (hF hfF)).resolve_right fun hfU => ?_
        have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (hUFloor f hfU)
        exact (not_le_of_gt (by decide +kernel :
          201 * 10 ^ 29 < 2 * 41000000000000000000 * 41000000000000000000))
          (hLower.trans hRestBound)
      have hfSize : f ≤ 245121951219 := by
        by_contra! hLarge
        have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (Nat.succ_le_of_lt hLarge)
        exact (not_le_of_gt (by decide +kernel :
          201 * 10 ^ 29 < 2 * 41000000000000000000 * (245121951219 + 1)))
          (hLower.trans hRestBound)
      have hSmallFactor : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
          f ≤ 245121951219 → f ≤ 165030587263 := by decide +kernel
      rw [← hProdSplit] at hEq hBound
      have hMixedFloor := Nat.mul_le_mul hdFloor (hFloor f hfS)
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 9) (jMax := 2)
        ha hMixedFloor hBound (by decide +kernel) (by decide +kernel)
      refine Or.inr (Or.inr ⟨a, j, d, f, ha, haMax, hjMax, hdU, hfS,
        hSmallFactor b hb c hc f hfS hfSize, ?_⟩)
      simpa only [Nat.mul_assoc] using hEq
  · have hFCore : F ⊆ S := by
      intro d hd
      exact (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hCard : F.card ≤ 3 := by
      by_contra! hLarge
      have hPower : (907039141 : ℕ) ^ 4 ≤ 907039141 ^ F.card :=
        Nat.pow_le_pow_right (by decide) hLarge
      exact (not_le_of_gt (by decide +kernel :
        201 * 10 ^ 29 < 2 * (907039141 : ℕ) ^ 4))
        ((Nat.mul_le_mul_left 2 (hPower.trans (hProdFloor F (fun _ hd => hd)))).trans hTwice)
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 103) (jMax := 29)
      ha hProdPos hBound (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hFCore, hCard, hEq⟩

end OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes
