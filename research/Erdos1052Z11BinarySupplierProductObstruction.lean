import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.Erdos1052Z11BinarySupplierProductObstruction

open scoped BigOperators

set_option exponentiation.threshold 2704 in
/-- The supplier product and a separate large binary seed prime cannot both fit the exponent budget. -/
theorem binary_supplier_product_obstruction {S : Finset ℕ} {m W p : ℕ}
    (hSCard : S.card ≤ 2) (hm : 5006 ≤ m) (hBudget : m ≤ W + 1258)
    (hProduct : 2 ^ W ≤ 4 * ∏ q ∈ S, (q + 1))
    (hSources : ∀ q ∈ S, q.Prime ∧ (q + 1 ≤ 2 ^ 1351 ∨ q ∣ 2 ^ m + 1))
    (hp : p.Prime) (hpOut : p ∉ S) (hpLarge : 2 ^ 2615 ≤ p) (hpDvd : p ∣ 2 ^ m + 1) : False := by
  let G := S.filter (fun q => 2 ^ 1351 < q + 1)
  have hGS : G ⊆ S := Finset.filter_subset _ _
  have hSmall (q : ℕ) (hq : q ∈ S) (hOut : q ∉ G) : q + 1 ≤ 2 ^ 1351 :=
    Nat.le_of_not_gt (fun hBig => hOut (Finset.mem_filter.mpr ⟨hq, hBig⟩))
  have hBasePos : 0 < (2 : ℕ) ^ 1351 := Nat.pow_pos Nat.zero_lt_two
  by_cases hG : G.Nonempty
  · have hGCard : G.card ≤ 2 := (Finset.card_le_card hGS).trans hSCard
    have hSmallCard : (S \ G).card ≤ 1 := by
      have hSplit := Finset.card_sdiff_add_card_eq_card hGS
      have hPos := Finset.card_pos.mpr hG
      omega
    have hSmallProd : (∏ q ∈ S \ G, (q + 1)) ≤ (2 : ℕ) ^ 1351 := calc
      _ ≤ ((2 : ℕ) ^ 1351) ^ (S \ G).card :=
        Finset.prod_le_pow_card (S \ G) (fun q : ℕ => q + 1) _ fun q hq =>
          hSmall q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2
      _ ≤ ((2 : ℕ) ^ 1351) ^ 1 := Nat.pow_le_pow_right hBasePos hSmallCard
      _ = _ := pow_one _
    have hBigProd : (∏ q ∈ G, (q + 1)) ≤ 4 * ∏ q ∈ G, q := calc
      _ ≤ ∏ q ∈ G, 2 * q := Finset.prod_le_prod' fun q hq => by
        have hPos := (hSources q (hGS hq)).1.pos
        omega
      _ = 2 ^ G.card * ∏ q ∈ G, q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hGCard)
    have hWBound : (2 : ℕ) ^ W ≤ 2 ^ 1355 * ∏ q ∈ G, q := calc
      _ ≤ 4 * ∏ q ∈ S, (q + 1) := hProduct
      _ = 4 * ((∏ q ∈ S \ G, (q + 1)) * (∏ q ∈ G, (q + 1))) := by
        rw [Finset.prod_sdiff hGS]
      _ ≤ 4 * (2 ^ 1351 * (4 * ∏ q ∈ G, q)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul hSmallProd hBigProd)
      _ = (4 * 2 ^ 1351 * 4) * ∏ q ∈ G, q := by ac_rfl
      _ = _ := by rw [show (4 : ℕ) * 2 ^ 1351 * 4 = 2 ^ 1355 by decide +kernel]
    let X : ℕ := 2 ^ m + 1
    have hXPos : 0 < X := Nat.succ_pos _
    have hAll : insert p G ⊆ X.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpDvd, hXPos.ne'⟩
      · obtain ⟨hqPrime, hqCases⟩ := hSources q (hGS hq)
        have hqBig := (Finset.mem_filter.mp hq).2
        exact Nat.mem_primeFactors.mpr ⟨hqPrime, hqCases.resolve_left hqBig.not_ge, hXPos.ne'⟩
    have hpNotG : p ∉ G := fun h => hpOut (hGS h)
    have hDvd : p * (∏ q ∈ G, q) ∣ X := by
      rw [← Finset.prod_insert (f := fun q : ℕ => q) hpNotG]
      exact (Finset.prod_dvd_prod_of_subset (insert p G) X.primeFactors (fun q : ℕ => q) hAll).trans
        (Nat.prod_primeFactors_dvd X)
    have hmPos : 0 < m := (by decide : 0 < 5006).trans_le hm
    have hXUpper : X < 2 ^ (m + 1) := calc
      X < 2 ^ m + 2 ^ m := Nat.add_lt_add_left
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hmPos) _
      _ = 2 ^ m * 2 := (Nat.mul_two _).symm
      _ = _ := (pow_succ _ _).symm
    have hPow : (2 : ℕ) ^ (W + 2615) < 2 ^ (m + 1356) := calc
      _ = 2 ^ W * 2 ^ 2615 := pow_add _ _ _
      _ ≤ (2 ^ 1355 * (∏ q ∈ G, q)) * p := Nat.mul_le_mul hWBound hpLarge
      _ = 2 ^ 1355 * (p * ∏ q ∈ G, q) := by ac_rfl
      _ ≤ 2 ^ 1355 * X := Nat.mul_le_mul_left _ (Nat.le_of_dvd hXPos hDvd)
      _ < 2 ^ 1355 * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left hXUpper (Nat.pow_pos Nat.zero_lt_two)
      _ = 2 ^ (1355 + (m + 1)) := (pow_add _ _ _).symm
      _ = _ := congrArg (fun j : ℕ => (2 : ℕ) ^ j) (by omega)
    have hIndex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
    omega
  · have hCap : (∏ q ∈ S, (q + 1)) ≤ ((2 : ℕ) ^ 1351) ^ 2 :=
      (Finset.prod_le_pow_card S (fun q : ℕ => q + 1) _ fun q hq =>
        hSmall q hq (fun hqG => hG ⟨q, hqG⟩)).trans
        (Nat.pow_le_pow_right hBasePos hSCard)
    have hPow : (2 : ℕ) ^ W ≤ 2 ^ 2704 := calc
      _ ≤ 4 * ∏ q ∈ S, (q + 1) := hProduct
      _ ≤ 4 * ((2 : ℕ) ^ 1351) ^ 2 := Nat.mul_le_mul_left 4 hCap
      _ = _ := by decide +kernel
    have hIndex := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
    omega

end OMA.Erdos1052Z11BinarySupplierProductObstruction
