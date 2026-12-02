import Erdos1052Z11UpperBinarySophieData

namespace OMA.Erdos1052Z11SixLargeSophie486Data

open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB)

set_option exponentiation.threshold 78000

/-- Size and eleven-adic residue conditions on one normalized binary block. -/
def SophieBlock486Checks (s a : ℕ) : Prop :=
  10 ^ 630 < a ∧ 4 * a ≤ 2 ^ (s + 3) ∧
    0 < a % 11 ^ 486 ∧ a % 11 ^ 486 + 10 ^ 503 < 11 ^ 486

private instance (s a : ℕ) : Decidable (SophieBlock486Checks s a) := by
  unfold SophieBlock486Checks
  infer_instance

/-- Check the normalized product and the two block conditions at one half-index. -/
def checkSixLargeSophieHalf486 (s : ℕ) : Bool :=
  let a := upperBinarySophieA s
  let b := upperBinarySophieB s
  decide ((2 ^ (2 * s) + 1) / 5 = a * b) &&
    (decide (SophieBlock486Checks s a) && decide (SophieBlock486Checks s b))

theorem six_large_sophie_half486_of_true {s : ℕ} (hs : checkSixLargeSophieHalf486 s = true) :
    (2 ^ (2 * s) + 1) / 5 = upperBinarySophieA s * upperBinarySophieB s ∧
      SophieBlock486Checks s (upperBinarySophieA s) ∧
      SophieBlock486Checks s (upperBinarySophieB s) := by
  obtain ⟨hProd, hBlocks⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hBlocks
  exact ⟨of_decide_eq_true hProd, of_decide_eq_true ha, of_decide_eq_true hb⟩

#print axioms six_large_sophie_half486_of_true

end OMA.Erdos1052Z11SixLargeSophie486Data
