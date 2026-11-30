import Erdos1052Z11NearExactTenSixthSuccessorShapes
import Erdos1052Z11NearSecondSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeventhSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data excludedFactor)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

open OMA.Erdos1052Z11NearSecondSupport (excluded_factor_not_dvd_second_successor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512

private theorem large_prime_mod_three_eq_one {m e d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hd : d ∈ P) (hdLarge : 5 < d) : d % 3 = 1 := by
  have hSourceThree := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
  have hNonzero : d % 3 ≠ 0 := by
    intro hZero
    have hEq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP d hd).1).mp
      (Nat.dvd_of_mod_eq_zero hZero)
    omega
  have hNotTwo : d % 3 ≠ 2 := by
    intro hTwo
    have hDiv : 3 ∣ d + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hTwo]
    have hEq := hSourceThree d hd hDiv
    omega
  omega

/-- The seventh successor is supported by the enlarged core, one earlier
exterior prime, or a mixed term with the smallest available factor. -/
theorem near_exact_ten_seventh_successor_shape {m e b c v : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hv : v ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hvMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), v ≤ q)
    (hvHi : v < 17 * 10 ^ 28 + 3 * 10 ^ 19) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 97 ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 31 ∧ j ≤ 8 ∧ d ∈ U ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ d f : ℕ, d ∈ U ∧ f ∈ availableFactors b c ∧ f = 907039141 ∧ v + 1 = 2 * d * f) := by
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
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  have hvTwo := (hP v hvP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hvMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hvP (show v + 1 < 2 * v by omega)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hvP hvOut hFactors
  have hProdPos : 0 < ∏ d ∈ F, d := Finset.prod_pos fun d hd => (hP d (hAllP (hAllFree (hF hd)))).1.pos
  have hFFloor (d : ℕ) (hd : d ∈ F) : 907039141 ≤ d := by
    rcases Finset.mem_union.mp (hF hd) with hdS | hdU
    · exact hFloor d hdS
    · exact (by decide : 907039141 ≤ 41000000000000000000).trans (hUFloor d hdU)
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ (17 * 10 ^ 28 + 3 * 10 ^ 19) := hEq ▸ Nat.succ_le_of_lt hvHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * (∏ d ∈ F, d) ≤ (17 * 10 ^ 28 + 3 * 10 ^ 19) :=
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
    have hRestBound : 2 * d * (∏ f ∈ G, f) ≤ 17 * 10 ^ 28 + 3 * 10 ^ 19 := by
      rwa [mul_assoc, hProdSplit]
    have hRestCard : G.card ≤ 1 := by
      by_contra! hLarge
      have hPower : (907039141 : ℕ) ^ 2 ≤ 907039141 ^ G.card :=
        Nat.pow_le_pow_right (by decide) hLarge
      have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor)
        (hPower.trans (hProdFloor G hGSub))
      exact (not_le_of_gt (by decide +kernel :
        17 * 10 ^ 28 + 3 * 10 ^ 19 < 2 * 41000000000000000000 * (907039141 : ℕ) ^ 2))
        (hLower.trans hRestBound)
    by_cases hEmpty : G = ∅
    · rw [hEmpty, Finset.prod_empty, mul_one] at hProdSplit
      rw [← hProdSplit] at hEq hBound
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 31) (jMax := 8)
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
          17 * 10 ^ 28 + 3 * 10 ^ 19 < 2 * 41000000000000000000 * 41000000000000000000))
          (hLower.trans hRestBound)
      have hOther : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
          f ≠ 907039141 → 2147477503 ≤ f := by decide +kernel
      have hfEq : f = 907039141 := by
        by_contra hOtherFactor
        have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor)
          (hOther b hb c hc f hfS hOtherFactor)
        exact (not_le_of_gt (by decide +kernel :
          17 * 10 ^ 28 + 3 * 10 ^ 19 < 2 * 41000000000000000000 * 2147477503))
          (hLower.trans hRestBound)
      rw [← hProdSplit] at hEq hBound
      have hMixedFloor := Nat.mul_le_mul hdFloor (hFloor f hfS)
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 2) (jMax := 0)
        ha hMixedFloor hBound (by decide +kernel) (by decide +kernel)
      have hjZero : j = 0 := by omega
      have haOne : a = 1 := by
        by_contra haOther
        have haTwo : a = 2 := by omega
        have hdMod := large_prime_mod_three_eq_one hP E hm4 (hUP hdU) (by omega)
        have hVMod : (v + 1) % 3 = 1 := by
          rw [hEq, haTwo, hjZero, hfEq]
          simp [Nat.mul_mod, hdMod]
        have hVDvd : 3 ∣ v := by
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod] at hVMod
          omega
        have hVThree := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP v hvP).1).mp hVDvd
        have hDLe : d ≤ v + 1 := by
          rw [hEq, haTwo, hjZero, hfEq]
          exact (Nat.le_mul_of_pos_right d (by decide : 0 < (907039141 : ℕ))).trans
            (Nat.le_mul_of_pos_left (d * 907039141) (by decide : 0 < (2 : ℕ) ^ 2 * 11 ^ 0))
        omega
      refine Or.inr (Or.inr ⟨d, f, hdU, hfS, hfEq, ?_⟩)
      simpa [haOne, hjZero, mul_assoc] using hEq
  · have hFCore : F ⊆ S := by
      intro d hd
      exact (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hCard : F.card ≤ 3 := by
      by_contra! hLarge
      have hPower : (907039141 : ℕ) ^ 4 ≤ 907039141 ^ F.card :=
        Nat.pow_le_pow_right (by decide) hLarge
      exact (not_le_of_gt (by decide +kernel :
        17 * 10 ^ 28 + 3 * 10 ^ 19 < 2 * (907039141 : ℕ) ^ 4))
        ((Nat.mul_le_mul_left 2 (hPower.trans (hProdFloor F (fun _ hd => hd)))).trans hTwice)
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 97) (jMax := 27)
      ha hProdPos hBound (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hFCore, hCard, hEq⟩

/-- The close prime supplies its excluded factor before the seventh minimum. -/
theorem excluded_factor_not_dvd_seventh_successor {m e b c v : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hv : v ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U)) :
    ¬ excludedFactor c ∣ v + 1 := by
  apply excluded_factor_not_dvd_second_successor (p := c) hP E hb hc hD
  have hVOut := Finset.sdiff_subset_sdiff_right P Finset.subset_union_left hv
  simpa only [Finset.insert_idem] using hVOut

end OMA.Erdos1052Z11NearExactTenSeventhSuccessorShapes
