import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BoundedCardProduct

open scoped BigOperators
open private bounded_of_card from OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

/-- A uniform bound on the number of simple primes bounds the product of all components
in the balance with repeated prime 11. -/
theorem product_bounded_of_card (K : ℕ) :
    ∃ B : ℕ, ∀ (m e : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
        2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p →
      P.card ≤ K → (2 ^ m * 11 ^ e * ∏ p ∈ P, p) ≤ B := by
  obtain ⟨B, hBound⟩ := bounded_of_card (K + 2) 1
  refine ⟨B, ?_⟩
  intro m e P hP E hCard
  let S : Finset ℕ := insert 0 (insert 1 P)
  let f (i : ℕ) := if i = 0 then 2 ^ m else if i = 1 then 11 ^ e else i
  have hZero : 0 ∉ insert 1 P := by
    intro h
    rcases Finset.mem_insert.mp h with hEq | hMem
    · exact (by decide : (0 : ℕ) ≠ 1) hEq
    · exact (hP 0 hMem).1.ne_zero rfl
  have hOne : 1 ∉ P := fun h => Nat.not_prime_one (hP 1 h).1
  have hf0 : f 0 = 2 ^ m := by simp [f]
  have hf1 : f 1 = 11 ^ e := by simp [f]
  have hFixed (p : ℕ) (hp : p ∈ P) : f p = p := by
    have hPrime := (hP p hp).1
    simp [f, hPrime.ne_zero, hPrime.ne_one]
  have hSCard : S.card ≤ K + 2 := by
    change (insert 0 (insert 1 P)).card ≤ K + 2
    rw [Finset.card_insert_of_notMem hZero, Finset.card_insert_of_notMem hOne]
    omega
  have hPos : ∀ i ∈ S, 0 < f i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hf0]
      positivity
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hf1]
      positivity
    rw [hFixed i hi]
    exact (hP i hi).1.pos
  have hRest : (∏ p ∈ P, f p) = ∏ p ∈ P, p :=
    Finset.prod_congr rfl hFixed
  have hShiftRest : (∏ p ∈ P, (f p + 1)) = ∏ p ∈ P, (p + 1) :=
    Finset.prod_congr rfl (fun p hp => congrArg (fun q => q + 1) (hFixed p hp))
  have hProd : (∏ i ∈ S, f i) = 2 ^ m * 11 ^ e * ∏ p ∈ P, p := by
    simp only [S, Finset.prod_insert hZero, Finset.prod_insert hOne, hf0, hf1, hRest, mul_assoc]
  have hShift : (∏ i ∈ S, (f i + 1)) = (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    simp only [S, Finset.prod_insert hZero, Finset.prod_insert hOne, hf0, hf1, hShiftRest, mul_assoc]
    rw [Nat.add_comm (11 ^ e) 1]
  have hDiv : (∏ i ∈ S, f i) ∣ 1 * ∏ i ∈ S, (f i + 1) := by
    rw [one_mul, hProd, hShift, E, pow_succ]
    exact ⟨2, by ring⟩
  rw [← hProd]
  exact hBound S f 1 hSCard hPos (by decide) le_rfl hDiv

/-- A uniform bound on the number of simple primes also bounds both seed powers. -/
theorem seed_powers_bounded_of_card (K : ℕ) :
    ∃ B : ℕ, ∀ (m e : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
        2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p →
      P.card ≤ K → 2 ^ m ≤ B ∧ 11 ^ e ≤ B := by
  obtain ⟨B, hBound⟩ := product_bounded_of_card K
  refine ⟨B, fun m e P hP E hCard => ?_⟩
  have hProduct := hBound m e P hP E hCard
  have hPos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hTwo : (2 : ℕ) ^ m ≤ 2 ^ m * 11 ^ e := Nat.le_mul_of_pos_right _ (by positivity)
  have hEleven : (11 : ℕ) ^ e ≤ 2 ^ m * 11 ^ e := Nat.le_mul_of_pos_left _ (by positivity)
  have hLe : 2 ^ m * 11 ^ e ≤ (2 ^ m * 11 ^ e * ∏ p ∈ P, p) :=
    Nat.le_mul_of_pos_right _ hPos
  exact ⟨hTwo.trans (hLe.trans hProduct), hEleven.trans (hLe.trans hProduct)⟩

end OMA.Erdos1052Z11BoundedCardProduct
