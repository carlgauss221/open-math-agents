import Erdos1052Z11NearFourSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private pair_product_le from Erdos1052Z11SupportedSieveAfterCore38
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private free from Erdos1052Z11Core45FarSieveData
open private close_free_data from Erdos1052Z11NearFourSuccessorShapes

private theorem bounded_successor_exponents {a j d L lower aMax jMax : ℕ}
    (ha : 1 ≤ a) (hd : lower ≤ d) (hBound : 2 ^ a * 11 ^ j * d ≤ L)
    (hTwoCut : L < 2 ^ (aMax + 1) * lower) (hElevenCut : L < 2 * 11 ^ (jMax + 1) * lower) :
    a ≤ aMax ∧ j ≤ jMax := by
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  constructor
  · by_contra! hA
    have hPower : (2 : ℕ) ^ (aMax + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hA
    have hLarge := Nat.mul_le_mul (hPower.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j))) hd
    exact (not_le_of_gt hTwoCut) (hLarge.trans hBound)
  · by_contra! hJ
    have hPower : (11 : ℕ) ^ (jMax + 1) ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) hJ
    exact (not_le_of_gt hElevenCut) ((Nat.mul_le_mul (Nat.mul_le_mul hTwo hPower) hd).trans hBound)

/-- The next exterior minimum has a successor supported by the core or by one earlier exterior prime. -/
theorem near_six_successor_shape {m e b c x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxHi : x < 223 * 10 ^ 22) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 80 ∧ j ≤ 23 ∧ F ⊆ insert c (free b) ∧ F.card ≤ 2 ∧
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 15 ∧ j ≤ 4 ∧ d ∈ U ∧ x + 1 = 2 ^ a * 11 ^ j * d) := by
  let D := insert c (coreWith2179742219647188991 b)
  let S := insert c (free b)
  obtain ⟨hFree, hNoEleven, hCover, hFloor⟩ := close_free_data hb hc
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
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ 223 * 10 ^ 22 := hEq ▸ Nat.succ_le_of_lt hxHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * (∏ d ∈ F, d) ≤ 223 * 10 ^ 22 :=
    (Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  by_cases hEarlier : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hEarlier
    have hdFloor := hUFloor d hdU
    have hOnly : F = {d} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hdF, ?_⟩
      intro v hv
      by_contra hNe
      have hPair := pair_product_le hProdPos hdF hv (Ne.symm hNe) hTwice
      have hTooLarge := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (hFFloor v hv)).trans hPair
      exact (not_le_of_gt (by decide +kernel :
        223 * 10 ^ 22 < 2 * 41000000000000000000 * 907039141)) hTooLarge
    rw [hOnly, Finset.prod_singleton] at hEq hBound
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 15) (jMax := 4) ha hdFloor hBound
      (by decide +kernel) (by decide +kernel)
    exact Or.inr ⟨a, j, d, ha, haMax, hjMax, hdU, hEq⟩
  · have hFCore : F ⊆ S := by
      intro d hd
      exact (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hCard : F.card ≤ 2 := by
      by_contra! hLarge
      have hProdFloor : (907039141 : ℕ) ^ F.card ≤ ∏ d ∈ F, d := by
        rw [← Finset.prod_const (s := F)]
        exact Finset.prod_le_prod' hFFloor
      have hPower : (907039141 : ℕ) ^ 3 ≤ 907039141 ^ F.card := Nat.pow_le_pow_right (by decide) hLarge
      exact (not_le_of_gt (by decide +kernel : 223 * 10 ^ 22 < 2 * (907039141 : ℕ) ^ 3))
        ((Nat.mul_le_mul_left 2 (hPower.trans hProdFloor)).trans hTwice)
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 80) (jMax := 23) ha hProdPos hBound
      (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hFCore, hCard, hEq⟩

end OMA.Erdos1052Z11NearSixSuccessorShapes
