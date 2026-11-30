import Erdos1052Z11TwoElevenDivisorsTailGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeElevenDivisorsTailGap

open scoped BigOperators
open OMA.Erdos1052Z11FixedFactorTailIteration
open private W from Erdos1052Z11Without240283
open private product_lt_of_two_in_three three_small_exteriors_of_fixed_factor_balance
  from Erdos1052Z11TwoElevenDivisorsTailGap

private theorem product_lt_of_three_in_four {Y : Finset ℕ} {x₁ x₂ x₃ x₄ a : ℕ}
    (hY : Y ⊆ {x₁, x₂, x₃, x₄}) (hCard : Y.card ≤ 3) (ha : 0 < a)
    (hx₁ : x₁ < 10 ^ a) (hx₂ : x₂ < 10 ^ (2 * a))
    (hx₃ : x₃ < 10 ^ (4 * a)) (hx₄ : x₄ < 10 ^ (8 * a)) :
    (∏ p ∈ Y, p) < 10 ^ (14 * a) := by
  have hPowerPos (k : ℕ) : 0 < (10 : ℕ) ^ k := Nat.pow_pos (by decide)
  have without_last {U : Finset ℕ} (hU : U ⊆ Y) (hOut : x₄ ∉ U) : U ⊆ {x₁, x₂, x₃} := by
    intro p hp
    have hpNe : p ≠ x₄ := fun hEq => hOut (hEq ▸ hp)
    simpa only [Finset.mem_insert, Finset.mem_singleton, hpNe, or_false] using hY (hU hp)
  by_cases hLast : x₄ ∈ Y
  · have hEraseCard : (Y.erase x₄).card ≤ 2 := by
      have hSize := Finset.card_erase_add_one hLast
      omega
    have hEraseProduct := product_lt_of_two_in_three
      (without_last (Finset.erase_subset _ _) (Finset.notMem_erase _ _)) hEraseCard ha hx₁ hx₂ hx₃
    calc
      (∏ p ∈ Y, p) = x₄ * ∏ p ∈ Y.erase x₄, p := (Finset.mul_prod_erase Y id hLast).symm
      _ ≤ x₄ * 10 ^ (6 * a) := Nat.mul_le_mul_left _ hEraseProduct.le
      _ < (10 : ℕ) ^ (8 * a) * 10 ^ (6 * a) :=
        Nat.mul_lt_mul_of_pos_right hx₄ (hPowerPos (6 * a))
      _ = 10 ^ (14 * a) := by rw [← pow_add, show 8 * a + 6 * a = 14 * a by omega]
  · have hSmall {p : ℕ} (hp : p ∈ Y) : p ≤ 10 ^ (4 * a) := by
      have hChoice := without_last (Finset.Subset.refl Y) hLast hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hChoice
      rcases hChoice with rfl | rfl | rfl
      · exact hx₁.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact hx₂.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact hx₃.le
    calc
      (∏ p ∈ Y, p) ≤ ((10 : ℕ) ^ (4 * a)) ^ Y.card :=
        Finset.prod_le_pow_card Y id _ fun p hp => hSmall hp
      _ ≤ ((10 : ℕ) ^ (4 * a)) ^ 3 := Nat.pow_le_pow_right (hPowerPos (4 * a)) hCard
      _ = 10 ^ (12 * a) := by rw [← pow_mul, show 4 * a * 3 = 12 * a by omega]
      _ < 10 ^ (14 * a) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- A four-element tail in the fixed-factor balance cannot support an eleven
seed of this size using at most three of its primes. -/
theorem no_balance_with_three_eleven_divisors {P D Y : Finset ℕ} {Q : ℚ} {E K a : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ 4) (hY : Y ⊆ P \ D) (hYCard : Y.card ≤ 3)
    (hK : 0 < K) (hSupport : E ≤ K * ∏ p ∈ Y, p) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2))
    (hE : K * 10 ^ (14 * a) ≤ E) (hBal : W E * Q * ∏ p ∈ P, W p = 2) : False := by
  have hFloor {b : ℕ} (hb : b ≤ 14 * a) : (10 : ℕ) ^ b ≤ E := calc
    _ ≤ 10 ^ (14 * a) := Nat.pow_le_pow_right (by decide) hb
    _ ≤ K * 10 ^ (14 * a) := Nat.le_mul_of_pos_left _ hK
    _ ≤ E := hE
  obtain ⟨x₁, hx₁, hx₁Small⟩ := exists_small_of_fixed_factor_balance
    hQ hP hD hTail ha hDen (hFloor (by omega)) hBal
  let D₁ := insert x₁ D
  obtain ⟨hx₁P, hx₁D⟩ := Finset.mem_sdiff.mp hx₁
  have hD₁ : D₁ ⊆ P := Finset.insert_subset hx₁P hD
  have hD₁Den : (Q * ∏ p ∈ D₁, W p).den ≤ 10 ^ (2 * a - 2) :=
    fixed_factor_den_le_insert ha hx₁D (hP x₁ hx₁P) hx₁Small hDen
  have hTailErase : P \ D₁ = (P \ D).erase x₁ := by
    ext p
    simp only [D₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  have hTail₁ : (P \ D₁).card ≤ 3 := by
    rw [hTailErase]
    have hSize := Finset.card_erase_add_one hx₁
    omega
  obtain ⟨x₂, x₃, x₄, hRemaining, hx₂Small, hx₃Small, hx₄Small⟩ :=
    three_small_exteriors_of_fixed_factor_balance hQ hP hD₁ hTail₁ (by omega : 2 ≤ 2 * a)
      hD₁Den (hFloor (by omega)) hBal
  have hTailEq : P \ D = {x₁, x₂, x₃, x₄} := calc
    _ = insert x₁ ((P \ D).erase x₁) := (Finset.insert_erase hx₁).symm
    _ = insert x₁ (P \ D₁) := by rw [hTailErase]
    _ = _ := by rw [hRemaining]
  have hYSub : Y ⊆ {x₁, x₂, x₃, x₄} := hTailEq ▸ hY
  have hx₃Bound : x₃ < 10 ^ (4 * a) := by
    simpa only [show 2 * (2 * a) = 4 * a by omega] using hx₃Small
  have hx₄Bound : x₄ < 10 ^ (8 * a) := by
    simpa only [show 4 * (2 * a) = 8 * a by omega] using hx₄Small
  have hProduct := product_lt_of_three_in_four hYSub hYCard (by omega : 0 < a)
    hx₁Small hx₂Small hx₃Bound hx₄Bound
  exact (lt_irrefl E) (hSupport.trans_lt ((Nat.mul_lt_mul_of_pos_left hProduct hK).trans_le hE))

#print axioms no_balance_with_three_eleven_divisors

end OMA.Erdos1052Z11ThreeElevenDivisorsTailGap
