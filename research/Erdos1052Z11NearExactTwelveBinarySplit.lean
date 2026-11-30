import Erdos1052Z11NearExactTwelveSeedSmall
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveBinarySplit

open scoped BigOperators
open OMA.Erdos1052Z11NearExactTwelveSeedSmall (binaryCoreFactors)
open private binary_core_product from Erdos1052Z11NearExactTwelveSeedSmall
open private dvd_prime_divisor_product squarefree_prime_product from Erdos1052Z11TwoSeedResidues

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

/-- For the binary valuation window, both Sophie Germain factors exceed the product
of the three remaining small factors and the cutoff for the ninth exterior. -/
theorem exists_large_binary_factors {m : ℕ} (hm4 : m % 4 = 2) (hmLo : 422 ≤ m) :
    ∃ A B : ℕ, 2 ^ m + 1 = A * B ∧
      (5 * 61 * 1933) * (3 * 10 ^ 37 + 7) < A ∧
      (5 * 61 * 1933) * (3 * 10 ^ 37 + 7) < B := by
  let k := m / 4
  let a := (2 : ℕ) ^ k
  let T := 2 * a ^ 2 + 1
  let S := 2 * a
  let L := T - S
  have hk : 105 ≤ k := by dsimp [k]; omega
  have hm : m = k * 4 + 2 := by dsimp [k]; omega
  have ha : 2 ≤ a := by
    change 2 ≤ (2 : ℕ) ^ k
    exact (by decide : (2 : ℕ) ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hSa : S ≤ a ^ 2 := by
    change 2 * a ≤ a ^ 2
    rw [pow_two]
    exact Nat.mul_le_mul_right a ha
  have hST : S ≤ T := by dsimp only [T]; omega
  have hTa : a ^ 2 ≤ T := by dsimp only [T]; omega
  have hLa : a ^ 2 ≤ L := by dsimp only [L, T]; omega
  have hPow : (2 : ℕ) ^ m = a ^ 4 * 4 := by
    rw [hm, pow_add, pow_mul]
    rfl
  have hT : T = L + S := (Nat.sub_add_cancel hST).symm
  have hExpand : L * (T + S) + S ^ 2 = T ^ 2 := by
    rw [hT]
    ring
  have hNum : (2 ^ m + 1) + S ^ 2 = T ^ 2 := by
    rw [hPow]
    dsimp only [T, S]
    ring
  have hFact : 2 ^ m + 1 = L * (T + S) := Nat.add_right_cancel (hNum.trans hExpand.symm)
  have hA2 : (2 : ℕ) ^ 210 ≤ a ^ 2 := by
    change (2 : ℕ) ^ 210 ≤ ((2 : ℕ) ^ k) ^ 2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hCap : (5 * 61 * 1933) * (3 * 10 ^ 37 + 7) < (2 : ℕ) ^ 210 := by decide +kernel
  exact ⟨L, T + S, hFact, (hCap.trans_le hA2).trans_le hLa,
    (hCap.trans_le hA2).trans_le (hTa.trans (Nat.le_add_right _ _))⟩

private theorem cover_product_le {z : ℕ} (hz : 0 < z) :
    (∏ p ∈ insert z binaryCoreFactors, p) ≤ (5 * 61 * 1933) * z := by
  by_cases hMem : z ∈ binaryCoreFactors
  · rw [Finset.insert_eq_of_mem hMem, binary_core_product]
    exact Nat.le_mul_of_pos_right _ hz
  · rw [Finset.prod_insert hMem, binary_core_product, Nat.mul_comm z]

/-- If one tail prime supplies the other seed and the ninth exterior lies below
the cutoff, the binary seed would require the remaining prime twice. -/
theorem no_small_third_with_binary_split {m F z x y : ℕ} {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hTail : P \ D = {z, x, y})
    (hzCap : z < 3 * 10 ^ 37 + 7) (hm4 : m % 4 = 2) (hmLo : 422 ≤ m)
    (hSeeds : (2 ^ m + 1) * F ∣ ∏ p ∈ P, p) (hyDiv : y ∣ F)
    (hCover : ∀ p ∈ D, p ∣ 2 ^ m + 1 → p ∈ binaryCoreFactors) : False := by
  have hMem (p : ℕ) (hp : p ∈ ({z, x, y} : Finset ℕ)) : p ∈ P :=
    (Finset.mem_sdiff.mp (hTail.symm ▸ hp)).1
  have hz := (hP z (hMem z (by simp))).pos
  have hx := hP x (hMem x (by simp))
  have hy := hP y (hMem y (by simp))
  have hSquare := Nat.squarefree_iff_prime_squarefree.mp (squarefree_prime_product hP)
  have hyNo : ¬ y ∣ 2 ^ m + 1 := fun hyB =>
    hSquare y hy ((mul_dvd_mul hyB hyDiv).trans hSeeds)
  have hBinary : 2 ^ m + 1 ∣ ∏ p ∈ P, p := (dvd_mul_right _ _).trans hSeeds
  have hFactorsLe {A : ℕ} (hA : A ∣ 2 ^ m + 1) (hxNo : ¬ x ∣ A) :
      A ≤ (5 * 61 * 1933) * (3 * 10 ^ 37 + 7) := by
    let G := insert z binaryCoreFactors
    have hSub : P.filter (fun p => p ∣ A) ⊆ G := by
      intro p hp
      obtain ⟨hpP, hpA⟩ := Finset.mem_filter.mp hp
      by_cases hpD : p ∈ D
      · exact Finset.mem_insert_of_mem (hCover p hpD (hpA.trans hA))
      · have hpTail : p ∈ ({z, x, y} : Finset ℕ) := hTail ▸ Finset.mem_sdiff.mpr ⟨hpP, hpD⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpTail
        rcases hpTail with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact (hxNo hpA).elim
        · exact (hyNo (hpA.trans hA)).elim
    have hGPos : 0 < ∏ p ∈ G, p := by
      apply Finset.prod_pos
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpCore
      · exact hz
      · simp only [binaryCoreFactors, Finset.mem_insert, Finset.mem_singleton] at hpCore
        rcases hpCore with rfl | rfl | rfl <;> decide
    have hDiv : A ∣ ∏ p ∈ G, p :=
      (dvd_prime_divisor_product hP (hA.trans hBinary)).trans
        (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hSub)
    exact (Nat.le_of_dvd hGPos hDiv).trans
      ((cover_product_le hz).trans (Nat.mul_le_mul_left _ hzCap.le))
  obtain ⟨A, B, hFact, hLargeA, hLargeB⟩ := exists_large_binary_factors hm4 hmLo
  have hxA : x ∣ A := by
    by_contra hxNo
    exact (not_le_of_gt hLargeA) (hFactorsLe (hFact.symm ▸ dvd_mul_right A B) hxNo)
  have hxB : x ∣ B := by
    by_contra hxNo
    exact (not_le_of_gt hLargeB) (hFactorsLe (hFact.symm ▸ dvd_mul_left B A) hxNo)
  exact hSquare x hx ((hFact.symm ▸ mul_dvd_mul hxA hxB).trans hBinary)

end OMA.Erdos1052Z11NearExactTwelveBinarySplit
