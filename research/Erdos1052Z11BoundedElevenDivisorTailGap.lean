import Erdos1052Z11TwoElevenDivisorsTailGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BoundedElevenDivisorTailGap

open scoped BigOperators
open OMA.Erdos1052Z11TwoElevenDivisorsTailGap (no_balance_with_two_eleven_divisors)
open private W from Erdos1052Z11Without240283
open private den_nat_ratio_dvd from Erdos1052Z11Core45ReducedDenominator

/-- A bounded marked prime can join the prefix. The remaining marked primes
then fall under the two-divisor bound. -/
theorem no_balance_after_bounded_eleven_divisor {P D V : Finset ℕ} {Q : ℚ} {E K a b y : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ 4) (hV : V ⊆ P \ D) (hVCard : V.card ≤ 3)
    (hK : 0 < K) (hSupport : E ≤ K * ∏ p ∈ V, p) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2))
    (hyV : y ∈ V) (hySize : y ≤ 10 ^ b)
    (hE : K * 10 ^ b * 10 ^ (6 * (a + b)) ≤ E)
    (hBal : W E * Q * ∏ p ∈ P, W p = 2) : False := by
  have hyTail := hV hyV
  obtain ⟨hyP, hyD⟩ := Finset.mem_sdiff.mp hyTail
  have hyPos := hP y hyP
  have hD' : insert y D ⊆ P := Finset.insert_subset hyP hD
  have hTailSet : P \ insert y D = (P \ D).erase y := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  have hTail' : (P \ insert y D).card ≤ 3 := by
    rw [hTailSet]
    have hSize := Finset.card_erase_add_one hyTail
    omega
  have hV' : V.erase y ⊆ P \ insert y D := by
    rw [hTailSet]
    intro p hp
    obtain ⟨hpNe, hpV⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨hpNe, hV hpV⟩
  have hVCard' : (V.erase y).card ≤ 2 := by
    have hSize := Finset.card_erase_add_one hyV
    omega
  have hPowerPos : 0 < (10 : ℕ) ^ b := Nat.pow_pos (by decide)
  have hSupport' : E ≤ K * 10 ^ b * ∏ p ∈ V.erase y, p := calc
    _ ≤ K * ∏ p ∈ V, p := hSupport
    _ = K * (y * ∏ p ∈ V.erase y, p) :=
      congrArg (K * ·) (Finset.mul_prod_erase V id hyV).symm
    _ = K * y * ∏ p ∈ V.erase y, p := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hySize)
  have hyRat : (y : ℚ) ≠ 0 := by exact_mod_cast hyPos.ne'
  have hyWeight : W y = ((↑(y + 1 : ℕ) : ℚ) / (y : ℚ)) := by
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hyRat]
  have hyDen : (W y).den ≤ 10 ^ b := by
    rw [hyWeight]
    exact (Nat.le_of_dvd hyPos (den_nat_ratio_dvd (y + 1) y)).trans hySize
  have hDen' : (Q * ∏ p ∈ insert y D, W p).den ≤ 10 ^ (a + b - 2) := by
    rw [Finset.prod_insert hyD, mul_comm (W y), ← mul_assoc]
    calc
      _ ≤ (Q * ∏ p ∈ D, W p).den * (W y).den :=
        Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
      _ ≤ 10 ^ (a - 2) * 10 ^ b := Nat.mul_le_mul hDen hyDen
      _ = _ := by rw [← pow_add, show a - 2 + b = a + b - 2 by omega]
  exact no_balance_with_two_eleven_divisors hQ hP hD' hTail' hV' hVCard'
    (Nat.mul_pos hK hPowerPos) hSupport' (by omega : 2 ≤ a + b) hDen' hE hBal

#print axioms no_balance_after_bounded_eleven_divisor

end OMA.Erdos1052Z11BoundedElevenDivisorTailGap
