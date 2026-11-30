import Erdos1052Z11NearMinimumSupport
import Mathlib.Data.Finset.Powerset
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthSuccessorShape

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

private def limit : ℕ := 2 * 10 ^ 37 + 3

private theorem four_core_factors_too_large {b c : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ G ∈ (availableFactors b c).powersetCard 4, limit < 2 * ∏ f ∈ G, f := by
  fin_cases hb <;> fin_cases hc <;> decide +kernel

/-- A successor in the tenth-prime window uses at most three core factors,
or one earlier exterior factor and at most one core factor. -/
theorem near_tenth_successor_shape {m e b c z : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hz : z ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ z + 1 →
      r ∈ insert c (coreWith2179742219647188991 b) ∪ U)
    (hzHi : z < 2 * 10 ^ 37 + 3) :
    (∃ a j : ℕ, ∃ F : Finset ℕ,
      1 ≤ a ∧ a ≤ 124 ∧ j ≤ 36 ∧ F ⊆ availableFactors b c ∧ F.card ≤ 3 ∧
        z + 1 = 2 ^ a * 11 ^ j * ∏ f ∈ F, f) ∨
    (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 58 ∧ j ≤ 16 ∧ d ∈ U ∧
      (f = 1 ∨ f ∈ availableFactors b c) ∧ z + 1 = 2 ^ a * 11 ^ j * f * d) := by
  let D := insert c (coreWith2179742219647188991 b)
  let S := availableFactors b c
  obtain ⟨_, hFree, hNoEleven, hCover, hFloor⟩ := available_factors_data hb hc
  have hAllP : D ∪ U ⊆ P := Finset.union_subset hD (fun d hd => (Finset.mem_sdiff.mp (hU hd)).1)
  have hAllFree : S ∪ U ⊆ D ∪ U := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdU
    · exact Finset.mem_union_left _ (hFree hdS)
    · exact Finset.mem_union_right _ hdU
  have hAllNoEleven : 11 ∉ S ∪ U := by
    intro hd
    rcases Finset.mem_union.mp hd with hdS | hdU
    · exact hNoEleven hdS
    · have := hUFloor 11 hdU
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
  obtain ⟨hzP, hzOut⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hzP hzOut hFactors
  have hFFloor (d : ℕ) (hd : d ∈ F) : 907039141 ≤ d := by
    rcases Finset.mem_union.mp (hF hd) with hdS | hdU
    · exact hFloor d hdS
    · exact (by decide : 907039141 ≤ 41000000000000000000).trans (hUFloor d hdU)
  have hBound : 2 ^ a * 11 ^ j * (∏ f ∈ F, f) ≤ limit := hEq ▸ Nat.succ_le_of_lt hzHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * (∏ f ∈ F, f) ≤ limit :=
    (Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  by_cases hEarlier : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hEarlier
    let G := F.erase d
    let f := ∏ g ∈ G, g
    have hGSub : G ⊆ F := Finset.erase_subset _ _
    have hProdSplit : d * f = ∏ q ∈ F, q := Finset.mul_prod_erase F (fun q => q) hdF
    have hRestBound : 2 * d * f ≤ limit := by rwa [Nat.mul_assoc, hProdSplit]
    have hRestPos : 0 < f :=
      Finset.prod_pos fun g hg => (by decide : 0 < 907039141).trans_le (hFFloor g (hGSub hg))
    have hRestCard : G.card ≤ 1 := by
      by_contra! hCard
      have hRestFloor : (907039141 : ℕ) ^ G.card ≤ f := by
        change (907039141 : ℕ) ^ G.card ≤ ∏ g ∈ G, g
        rw [← Finset.prod_const (s := G)]
        exact Finset.prod_le_prod' fun g hg => hFFloor g (hGSub hg)
      have hPow : (907039141 : ℕ) ^ 2 ≤ 907039141 ^ G.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hMin := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hUFloor d hdU)) (hPow.trans hRestFloor)
      exact (by decide +kernel : limit < 2 * 41000000000000000000 * 907039141 ^ 2).not_ge
        (hMin.trans hRestBound)
    have hSource : f = 1 ∨ f ∈ S := by
      by_cases hEmpty : G = ∅
      · exact Or.inl (by simp [f, hEmpty])
      · have hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        obtain ⟨g, hG⟩ := Finset.card_eq_one.mp (hRestCard.antisymm (Finset.card_pos.mpr hNonempty))
        have hgF := hGSub (hG.symm ▸ Finset.mem_singleton_self g)
        have hf : f = g := by simp [f, hG]
        rw [hf]
        refine Or.inr ((Finset.mem_union.mp (hF hgF)).resolve_right fun hgU => ?_)
        have hMin := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hUFloor d hdU)) (hUFloor g hgU)
        exact (by decide +kernel : limit < 2 * 41000000000000000000 * 41000000000000000000).not_ge
          (hMin.trans (hf ▸ hRestBound))
    have hMixedEq : z + 1 = 2 ^ a * 11 ^ j * f * d := by
      rw [hEq, ← hProdSplit]
      ac_rfl
    have hMixedBound : 2 ^ a * 11 ^ j * (f * d) ≤ limit := by
      rw [← Nat.mul_assoc, ← hMixedEq]
      exact Nat.succ_le_of_lt hzHi
    have hMixedFloor := (hUFloor d hdU).trans (Nat.le_mul_of_pos_left _ hRestPos)
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents ha hMixedFloor hMixedBound
      (aMax := 58) (jMax := 16) (by decide +kernel) (by decide +kernel)
    exact Or.inr ⟨a, j, d, f, ha, haMax, hjMax, hdU, hSource, hMixedEq⟩
  · have hFCore : F ⊆ S := by
      intro d hd
      exact (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hCard : F.card ≤ 3 := by
      by_contra! hLarge
      obtain ⟨G, hG, hGCard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ F.card)
      have hPow := Finset.mem_powersetCard.mpr ⟨hG.trans hFCore, hGCard⟩
      have hProd : (∏ f ∈ G, f) ≤ ∏ f ∈ F, f :=
        Finset.prod_le_prod_of_subset_of_one_le hG (fun q _ => Nat.zero_le q)
          (fun q hq _ => (by decide : 1 ≤ 907039141).trans (hFFloor q hq))
      exact (four_core_factors_too_large hb hc G hPow).not_ge
        ((Nat.mul_le_mul_left 2 hProd).trans hTwice)
    have hProdPos : 0 < ∏ f ∈ F, f :=
      Finset.prod_pos fun f hf => (by decide : 0 < 907039141).trans_le (hFFloor f hf)
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents ha hProdPos hBound
      (aMax := 124) (jMax := 36) (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hFCore, hCard, hEq⟩

end OMA.Erdos1052Z11NearTenthSuccessorShape
