import Erdos1052Z11FixedFactorTailIteration
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoElevenDivisorsTailGap

open scoped BigOperators
open OMA.Erdos1052Z11FixedFactorTailIteration
open private W from Erdos1052Z11Without240283

private theorem product_lt_of_two_in_three {Y : Finset ℕ} {x₁ x₂ x₃ a : ℕ}
    (hY : Y ⊆ {x₁, x₂, x₃}) (hCard : Y.card ≤ 2) (ha : 0 < a)
    (hx₁ : x₁ < 10 ^ a) (hx₂ : x₂ < 10 ^ (2 * a)) (hx₃ : x₃ < 10 ^ (4 * a)) :
    (∏ p ∈ Y, p) < 10 ^ (6 * a) := by
  have hPowerPos (k : ℕ) : 0 < (10 : ℕ) ^ k := Nat.pow_pos (by decide)
  have hSmall {p : ℕ} (hp : p ∈ Y) (hp₃ : p ≠ x₃) : p ≤ 10 ^ (2 * a) := by
    have hpChoice := hY hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpChoice
    rcases hpChoice with rfl | rfl | hpEq
    · exact hx₁.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hx₂.le
    · exact (hp₃ hpEq).elim
  have hProdBound {U : Finset ℕ} (hU : U ⊆ Y) (hOut : x₃ ∉ U) :
      (∏ p ∈ U, p) ≤ ((10 : ℕ) ^ (2 * a)) ^ U.card :=
    Finset.prod_le_pow_card U id _ fun p hp => hSmall (hU hp) (fun hpEq => hOut (hpEq ▸ hp))
  by_cases hX₃ : x₃ ∈ Y
  · have hEraseCard : (Y.erase x₃).card ≤ 1 := by
      have hSize := Finset.card_erase_add_one hX₃
      omega
    have hEraseProd : (∏ p ∈ Y.erase x₃, p) ≤ 10 ^ (2 * a) := by
      calc
        _ ≤ ((10 : ℕ) ^ (2 * a)) ^ (Y.erase x₃).card :=
          hProdBound (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
        _ ≤ _ := by
          simpa only [pow_one] using Nat.pow_le_pow_right (hPowerPos (2 * a)) hEraseCard
    calc
      (∏ p ∈ Y, p) = x₃ * ∏ p ∈ Y.erase x₃, p := (Finset.mul_prod_erase Y id hX₃).symm
      _ ≤ x₃ * 10 ^ (2 * a) := Nat.mul_le_mul_left _ hEraseProd
      _ < (10 : ℕ) ^ (4 * a) * 10 ^ (2 * a) :=
        Nat.mul_lt_mul_of_pos_right hx₃ (hPowerPos (2 * a))
      _ = 10 ^ (6 * a) := by rw [← pow_add, show 4 * a + 2 * a = 6 * a by omega]
  · calc
      (∏ p ∈ Y, p) ≤ ((10 : ℕ) ^ (2 * a)) ^ Y.card :=
        hProdBound (Finset.Subset.refl Y) hX₃
      _ ≤ ((10 : ℕ) ^ (2 * a)) ^ 2 := Nat.pow_le_pow_right (hPowerPos (2 * a)) hCard
      _ = 10 ^ (4 * a) := by rw [← pow_mul, show 2 * a * 2 = 4 * a by omega]
      _ < 10 ^ (6 * a) := Nat.pow_lt_pow_right (by decide) (by omega)

private theorem three_small_exteriors_of_fixed_factor_balance {P D : Finset ℕ} {Q : ℚ} {E a : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ 3) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2))
    (hE : 10 ^ (4 * a) ≤ E) (hBal : W E * Q * ∏ p ∈ P, W p = 2) :
    ∃ x₁ x₂ x₃ : ℕ, P \ D = {x₁, x₂, x₃} ∧
      x₁ < 10 ^ a ∧ x₂ < 10 ^ (2 * a) ∧ x₃ < 10 ^ (4 * a) := by
  have hFloor {b : ℕ} (hb : b ≤ 4 * a) : (10 : ℕ) ^ b ≤ E :=
    (Nat.pow_le_pow_right (by decide) hb).trans hE
  have hTailLe {U : Finset ℕ} (hDU : D ⊆ U) : (P \ U).card ≤ 4 := by
    have hSub : P \ U ⊆ P \ D := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,
        fun hpD => (Finset.mem_sdiff.mp hp).2 (hDU hpD)⟩
    exact (Finset.card_le_card hSub).trans (hTail.trans (by decide))
  obtain ⟨x₁, hx₁, hx₁Small⟩ := exists_small_of_fixed_factor_balance
    hQ hP hD (hTail.trans (by decide)) ha hDen (hFloor (by omega)) hBal
  let D₁ := insert x₁ D
  have hD₁ : D₁ ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hx₁).1 hD
  have hD₁Den : (Q * ∏ p ∈ D₁, W p).den ≤ 10 ^ (2 * a - 2) :=
    fixed_factor_den_le_insert ha (Finset.mem_sdiff.mp hx₁).2 (hP x₁ (Finset.mem_sdiff.mp hx₁).1)
      hx₁Small hDen
  have hDD₁ : D ⊆ D₁ := Finset.subset_insert _ _
  obtain ⟨x₂, hx₂, hx₂Small⟩ := exists_small_of_fixed_factor_balance
    hQ hP hD₁ (hTailLe hDD₁) (by omega) hD₁Den (hFloor (by omega)) hBal
  let D₂ := insert x₂ D₁
  have hD₂ : D₂ ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hx₂).1 hD₁
  have hD₂Den : (Q * ∏ p ∈ D₂, W p).den ≤ 10 ^ (4 * a - 2) := by
    rw [show 4 * a - 2 = 2 * (2 * a) - 2 by omega]
    exact fixed_factor_den_le_insert (by omega : 2 ≤ 2 * a) (Finset.mem_sdiff.mp hx₂).2
      (hP x₂ (Finset.mem_sdiff.mp hx₂).1) hx₂Small hD₁Den
  have hDD₂ : D ⊆ D₂ := hDD₁.trans (Finset.subset_insert _ _)
  obtain ⟨x₃, hx₃, hx₃Small⟩ := exists_small_of_fixed_factor_balance
    hQ hP hD₂ (hTailLe hDD₂) (by omega) hD₂Den (hFloor (by omega)) hBal
  obtain ⟨hx₂₁, hx₂D⟩ : x₂ ≠ x₁ ∧ x₂ ∉ D := by
    simpa only [D₁, Finset.mem_insert, not_or] using (Finset.mem_sdiff.mp hx₂).2
  obtain ⟨hx₃₂, hx₃₁, hx₃D⟩ : x₃ ≠ x₂ ∧ x₃ ≠ x₁ ∧ x₃ ∉ D := by
    simpa only [D₂, D₁, Finset.mem_insert, not_or] using (Finset.mem_sdiff.mp hx₃).2
  have hXSub : ({x₁, x₂, x₃} : Finset ℕ) ⊆ P \ D :=
    Finset.insert_subset hx₁ (Finset.insert_subset
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx₂).1, hx₂D⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx₃).1, hx₃D⟩)))
  have hXCard : ({x₁, x₂, x₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx₂₁.symm, hx₃₁.symm]), Finset.card_pair hx₃₂.symm]
  have hTailEq : P \ D = ({x₁, x₂, x₃} : Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le hXSub (hTail.trans hXCard.ge)).symm
  exact ⟨x₁, x₂, x₃, hTailEq, hx₁Small, hx₂Small, hx₃Small⟩

/-- The abundance balance forces three small tail primes. Two of them
cannot support an eleven seed at the stated scale. -/
theorem no_balance_with_two_eleven_divisors {P D Y : Finset ℕ} {Q : ℚ} {E K a : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ 3) (hY : Y ⊆ P \ D) (hYCard : Y.card ≤ 2)
    (hK : 0 < K) (hSupport : E ≤ K * ∏ p ∈ Y, p) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2))
    (hE : K * 10 ^ (6 * a) ≤ E) (hBal : W E * Q * ∏ p ∈ P, W p = 2) : False := by
  have hELo : (10 : ℕ) ^ (4 * a) ≤ E := calc
    _ ≤ 10 ^ (6 * a) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ K * 10 ^ (6 * a) := Nat.le_mul_of_pos_left _ hK
    _ ≤ E := hE
  obtain ⟨x₁, x₂, x₃, hTailEq, hx₁Small, hx₂Small, hx₃Small⟩ :=
    three_small_exteriors_of_fixed_factor_balance hQ hP hD hTail ha hDen hELo hBal
  have hYSub : Y ⊆ {x₁, x₂, x₃} := hTailEq ▸ hY
  have hYProduct := product_lt_of_two_in_three hYSub hYCard (by omega : 0 < a) hx₁Small hx₂Small hx₃Small
  exact (lt_irrefl E) (hSupport.trans_lt ((Nat.mul_lt_mul_of_pos_left hYProduct hK).trans_le hE))

/-- A single divisor in the tail cannot support an eleven seed at the
smaller scale obtained from the largest of the three successive bounds. -/
theorem no_balance_with_one_eleven_divisor {P D Y : Finset ℕ} {Q : ℚ} {E K a : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ 3) (hY : Y ⊆ P \ D) (hYCard : Y.card ≤ 1)
    (hK : 0 < K) (hSupport : E ≤ K * ∏ p ∈ Y, p) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2))
    (hE : K * 10 ^ (4 * a) ≤ E) (hBal : W E * Q * ∏ p ∈ P, W p = 2) : False := by
  let L := (10 : ℕ) ^ (4 * a)
  have hELo : L ≤ E := (Nat.le_mul_of_pos_left L hK).trans hE
  obtain ⟨x₁, x₂, x₃, hTailEq, hx₁Small, hx₂Small, hx₃Small⟩ :=
    three_small_exteriors_of_fixed_factor_balance hQ hP hD hTail ha hDen hELo hBal
  have hYSub : Y ⊆ {x₁, x₂, x₃} := hTailEq ▸ hY
  have hSmall {p : ℕ} (hp : p ∈ Y) : p < L := by
    have hpChoice := hYSub hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpChoice
    rcases hpChoice with rfl | rfl | rfl
    · exact hx₁Small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hx₂Small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hx₃Small
  have hL : 1 < L :=
    (by decide : 1 < (10 : ℕ) ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hYProduct : (∏ p ∈ Y, p) < L := calc
    _ ≤ (L - 1) ^ Y.card := Finset.prod_le_pow_card Y id _ fun p hp => by
      change p ≤ L - 1
      have hpBound := hSmall hp
      omega
    _ ≤ (L - 1) ^ 1 := Nat.pow_le_pow_right (by omega) hYCard
    _ = L - 1 := pow_one _
    _ < L := by omega
  exact (lt_irrefl E) (hSupport.trans_lt ((Nat.mul_lt_mul_of_pos_left hYProduct hK).trans_le hE))

#print axioms no_balance_with_one_eleven_divisor
#print axioms no_balance_with_two_eleven_divisors

end OMA.Erdos1052Z11TwoElevenDivisorsTailGap
