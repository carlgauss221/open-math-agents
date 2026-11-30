import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.Erdos1052Z11BinarySupplierProductObstruction

open scoped BigOperators

set_option exponentiation.threshold 2704

private theorem supplier_power_bound {S B : Finset ℕ} {W k : ℕ}
    (hPart : B = S.filter (fun q => 2 ^ 1351 < q + 1))
    (hProduct : 2 ^ W ≤ 2 ^ k * ∏ q ∈ S, (q + 1))
    (hBPos : ∀ q ∈ B, 0 < q) :
    (2 : ℕ) ^ W ≤ 2 ^ (k + B.card + 1351 * (S \ B).card) * ∏ q ∈ B, q := by
  have hBS : B ⊆ S := hPart.symm ▸ Finset.filter_subset _ _
  have hSmall (q : ℕ) (hq : q ∈ S \ B) : q + 1 ≤ 2 ^ 1351 := by
    obtain ⟨hqS, hqB⟩ := Finset.mem_sdiff.mp hq
    exact Nat.le_of_not_gt (fun hBig => hqB (hPart.symm ▸ Finset.mem_filter.mpr ⟨hqS, hBig⟩))
  have hSmallProd : (∏ q ∈ S \ B, (q + 1)) ≤ (2 : ℕ) ^ (1351 * (S \ B).card) := calc
    _ ≤ ((2 : ℕ) ^ 1351) ^ (S \ B).card := Finset.prod_le_pow_card (S \ B) (fun q => q + 1) _ hSmall
    _ = _ := (pow_mul _ _ _).symm
  have hBigProd : (∏ q ∈ B, (q + 1)) ≤ 2 ^ B.card * ∏ q ∈ B, q := calc
    _ ≤ ∏ q ∈ B, 2 * q := Finset.prod_le_prod' fun q hq => by
      have hPos := hBPos q hq
      omega
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  calc
    _ ≤ 2 ^ k * ∏ q ∈ S, (q + 1) := hProduct
    _ = 2 ^ k * ((∏ q ∈ S \ B, (q + 1)) * (∏ q ∈ B, (q + 1))) := by
      rw [Finset.prod_sdiff hBS]
    _ ≤ 2 ^ k * (2 ^ (1351 * (S \ B).card) * (2 ^ B.card * ∏ q ∈ B, q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hSmallProd hBigProd)
    _ = _ := by rw [pow_add, pow_add]; ac_rfl

/-- With every supplier below the threshold, counting the factors bounds the binary exponent. -/
theorem binary_exponent_le_of_empty_large_suppliers {S B : Finset ℕ} {m W k : ℕ}
    (hPart : B = S.filter (fun q => 2 ^ 1351 < q + 1)) (hEmpty : B = ∅)
    (hBudget : m ≤ W + 1258) (hProduct : 2 ^ W ≤ 2 ^ k * ∏ q ∈ S, (q + 1)) :
    m ≤ 1258 + k + 1351 * S.card := by
  have hBPos : ∀ q ∈ B, 0 < q := by simp [hEmpty]
  have hPow : (2 : ℕ) ^ W ≤ 2 ^ (k + 1351 * S.card) := by
    simpa only [hEmpty, Finset.card_empty, add_zero, Finset.sdiff_empty,
      Finset.prod_empty, mul_one] using supplier_power_bound hPart hProduct hBPos
  have hIndex := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
  omega

/-- A large binary prime outside the large suppliers makes their product exceed the seed. -/
theorem binary_spare_prime_obstruction {S B : Finset ℕ} {m W k p : ℕ}
    (hPart : B = S.filter (fun q => 2 ^ 1351 < q + 1))
    (hm : 0 < m) (hBudget : m ≤ W + 1258)
    (hProduct : 2 ^ W ≤ 2 ^ k * ∏ q ∈ S, (q + 1))
    (hSources : ∀ q ∈ S, q.Prime ∧ (q + 1 ≤ 2 ^ 1351 ∨ q ∣ 2 ^ m + 1))
    (hp : p.Prime) (hpOut : p ∉ B)
    (hpLarge : 2 ^ (1259 + k + B.card + 1351 * (S \ B).card) ≤ p)
    (hpDvd : p ∣ 2 ^ m + 1) : False := by
  let L := k + B.card + 1351 * (S \ B).card
  let X : ℕ := 2 ^ m + 1
  have hBS : B ⊆ S := hPart.symm ▸ Finset.filter_subset _ _
  have hBPos (q : ℕ) (hq : q ∈ B) : 0 < q := (hSources q (hBS hq)).1.pos
  have hWBound : (2 : ℕ) ^ W ≤ 2 ^ L * ∏ q ∈ B, q := supplier_power_bound hPart hProduct hBPos
  have hpBound : (2 : ℕ) ^ (1259 + L) ≤ p := by
    simpa only [L, Nat.add_assoc] using hpLarge
  have hXPos : 0 < X := Nat.succ_pos _
  have hAll : insert p B ⊆ X.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpDvd, hXPos.ne'⟩
    · obtain ⟨hqPrime, hqCases⟩ := hSources q (hBS hq)
      rw [hPart] at hq
      have hqBig := (Finset.mem_filter.mp hq).2
      exact Nat.mem_primeFactors.mpr ⟨hqPrime, hqCases.resolve_left hqBig.not_ge, hXPos.ne'⟩
  have hDvd : p * (∏ q ∈ B, q) ∣ X := by
    rw [← Finset.prod_insert (f := fun q : ℕ => q) hpOut]
    exact (Finset.prod_dvd_prod_of_subset (insert p B) X.primeFactors (fun q : ℕ => q) hAll).trans
      (Nat.prod_primeFactors_dvd X)
  have hXUpper : X < 2 ^ (m + 1) := calc
    X < 2 ^ m + 2 ^ m := Nat.add_lt_add_left
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hm) _
    _ = 2 ^ m * 2 := (Nat.mul_two _).symm
    _ = _ := (pow_succ _ _).symm
  have hPow : (2 : ℕ) ^ (W + (1259 + L)) < 2 ^ (L + (m + 1)) := calc
    _ = 2 ^ W * 2 ^ (1259 + L) := pow_add _ _ _
    _ ≤ (2 ^ L * (∏ q ∈ B, q)) * p := Nat.mul_le_mul hWBound hpBound
    _ = 2 ^ L * (p * ∏ q ∈ B, q) := by ac_rfl
    _ ≤ 2 ^ L * X := Nat.mul_le_mul_left _ (Nat.le_of_dvd hXPos hDvd)
    _ < 2 ^ L * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left hXUpper (Nat.pow_pos Nat.zero_lt_two)
    _ = _ := (pow_add _ _ _).symm
  have hIndex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
  omega

/-- The supplier product and a separate large binary seed prime cannot both fit the exponent budget. -/
theorem binary_supplier_product_obstruction {S : Finset ℕ} {m W p : ℕ}
    (hSCard : S.card ≤ 2) (hm : 5006 ≤ m) (hBudget : m ≤ W + 1258)
    (hProduct : 2 ^ W ≤ 4 * ∏ q ∈ S, (q + 1))
    (hSources : ∀ q ∈ S, q.Prime ∧ (q + 1 ≤ 2 ^ 1351 ∨ q ∣ 2 ^ m + 1))
    (hp : p.Prime) (hpOut : p ∉ S) (hpLarge : 2 ^ 2615 ≤ p) (hpDvd : p ∣ 2 ^ m + 1) : False := by
  let B := S.filter (fun q => 2 ^ 1351 < q + 1)
  have hPart : B = S.filter (fun q => 2 ^ 1351 < q + 1) := rfl
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hProduct' : (2 : ℕ) ^ W ≤ 2 ^ (2 : ℕ) * ∏ q ∈ S, (q + 1) := hProduct
  by_cases hEmpty : B = ∅
  · have hIndex := binary_exponent_le_of_empty_large_suppliers hPart hEmpty hBudget hProduct'
    omega
  · have hBCard : B.card ≤ 2 := (Finset.card_le_card hBS).trans hSCard
    have hBPos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    have hSmallCard : (S \ B).card ≤ 1 := by
      have hSplit := Finset.card_sdiff_add_card_eq_card hBS
      omega
    have hpBound : (2 : ℕ) ^ (1259 + 2 + B.card + 1351 * (S \ B).card) ≤ p :=
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hpLarge
    exact binary_spare_prime_obstruction hPart ((by decide : 0 < 5006).trans_le hm)
      hBudget hProduct' hSources hp (fun h => hpOut (hBS h)) hpBound hpDvd

end OMA.Erdos1052Z11BinarySupplierProductObstruction
