import Erdos1052Z11NearMinimumSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private pair_product_le from Erdos1052Z11SupportedSieveAfterCore38
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

private theorem cofactor_card_le_two {b c : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hBound : 2 * (∏ d ∈ F, d) ≤ 22 * 10 ^ 26) : F.card ≤ 2 := by
  have hFloor : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ d ∈ availableFactors b c, d ≠ 907039141 → 2000000000 ≤ d := by decide +kernel
  by_contra! hLarge
  by_cases hSmall : 907039141 ∈ F
  · let R := F.erase 907039141
    have hRCard : 2 ≤ R.card := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem hSmall]
      omega
    have hRProd : (2000000000 : ℕ) ^ R.card ≤ ∏ d ∈ R, d := by
      rw [← Finset.prod_const (s := R)]
      apply Finset.prod_le_prod'
      intro d hd
      obtain ⟨hdNe, hdF⟩ := Finset.mem_erase.mp hd
      exact hFloor b hb c hc d (hF hdF) hdNe
    have hRPower : (2000000000 : ℕ) ^ 2 ≤ ∏ d ∈ R, d :=
      (Nat.pow_le_pow_right (by decide : 0 < (2000000000 : ℕ)) hRCard).trans hRProd
    have hSplit : 907039141 * (∏ d ∈ R, d) = ∏ d ∈ F, d :=
      Finset.mul_prod_erase F (fun d => d) hSmall
    have hTooLarge : 2 * 907039141 * (2000000000 : ℕ) ^ 2 ≤ 2 * (∏ d ∈ F, d) := calc
      _ ≤ 2 * 907039141 * (∏ d ∈ R, d) := Nat.mul_le_mul_left _ hRPower
      _ = _ := by rw [mul_assoc, hSplit]
    exact (not_le_of_gt (by decide +kernel : 22 * 10 ^ 26 < 2 * 907039141 * (2000000000 : ℕ) ^ 2))
      (hTooLarge.trans hBound)
  · have hFProd : (2000000000 : ℕ) ^ F.card ≤ ∏ d ∈ F, d := by
      rw [← Finset.prod_const (s := F)]
      exact Finset.prod_le_prod' fun d hd => hFloor b hb c hc d (hF hd) (fun eq => hSmall (eq ▸ hd))
    have hPower : (2000000000 : ℕ) ^ 3 ≤ 2000000000 ^ F.card := Nat.pow_le_pow_right (by decide) hLarge
    exact (not_le_of_gt (by decide +kernel : 22 * 10 ^ 26 < 2 * (2000000000 : ℕ) ^ 3))
      ((Nat.mul_le_mul_left 2 (hPower.trans hFProd)).trans hBound)

/-- Below the fifth-minimum cutoff, the successor uses at most two available core factors or one earlier prime. -/
theorem near_fifth_successor_shape {m e b c x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxHi : x < 22 * 10 ^ 26) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 90 ∧ j ≤ 25 ∧ F ⊆ availableFactors b c ∧ F.card ≤ 2 ∧
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 25 ∧ j ≤ 7 ∧ d ∈ U ∧ x + 1 = 2 ^ a * 11 ^ j * d) := by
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
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxTwo := (hP x hxP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hxMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hxP (show x + 1 < 2 * x by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  have hProdPos : 0 < ∏ d ∈ F, d := Finset.prod_pos fun d hd => (hP d (hAllP (hAllFree (hF hd)))).1.pos
  have hFFloor (d : ℕ) (hd : d ∈ F) : 907039141 ≤ d := by
    rcases Finset.mem_union.mp (hF hd) with hdS | hdU
    · exact hFloor d hdS
    · exact (by decide : 907039141 ≤ 41000000000000000000).trans (hUFloor d hdU)
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ 22 * 10 ^ 26 := hEq ▸ Nat.succ_le_of_lt hxHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * (∏ d ∈ F, d) ≤ 22 * 10 ^ 26 :=
    (Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  by_cases hEarlier : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hEarlier
    have hOnly : F = {d} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hdF, ?_⟩
      intro v hv
      by_contra hNe
      have hPair := pair_product_le hProdPos hdF hv (Ne.symm hNe) hTwice
      have hTooLarge := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hUFloor d hdU)) (hFFloor v hv)).trans hPair
      exact (not_le_of_gt (by decide +kernel :
        22 * 10 ^ 26 < 2 * 41000000000000000000 * 907039141)) hTooLarge
    rw [hOnly, Finset.prod_singleton] at hEq hBound
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 25) (jMax := 7) ha (hUFloor d hdU) hBound
      (by decide +kernel) (by decide +kernel)
    exact Or.inr ⟨a, j, d, ha, haMax, hjMax, hdU, hEq⟩
  · have hFCore : F ⊆ S := by
      intro d hd
      exact (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hCard := cofactor_card_le_two hb hc hFCore hTwice
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 90) (jMax := 25) ha hProdPos hBound
      (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hFCore, hCard, hEq⟩

end OMA.Erdos1052Z11NearFifthSuccessorShapes
