import Erdos1052Z11NestedSophieDivisibility

namespace OMA.Erdos1052Z11UpperBinarySophieData

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

/-- The plus factor takes the divisor of five when five divides it. -/
def upperBinarySophieA (s : ℕ) : ℕ :=
  let plus := sophiePlus s
  if 5 ∣ plus then plus / 5 else plus

/-- The minus factor takes the divisor of five in the other orientation. -/
def upperBinarySophieB (s : ℕ) : ℕ :=
  let minus := sophieMinus s
  if 5 ∣ sophiePlus s then minus else minus / 5

/-- Size and residue bounds for one of the normalized Sophie Germain blocks. -/
def UpperSophieBlockChecks (s a : ℕ) : Prop :=
  10 ^ 630 < a ∧ 4 * a ≤ 2 ^ (s + 3) ∧
    ∀ l : ℕ, l ≤ 14 →
      0 < a % 11 ^ (44 * l + 2) ∧
      a % 11 ^ (44 * l + 2) + 10 ^ (45 * l) < 11 ^ (44 * l + 2)

private def checkSophieBlock (s a : ℕ) : Bool :=
  decide (10 ^ 630 < a ∧ 4 * a ≤ 2 ^ (s + 3)) &&
    (List.range 15).all fun l =>
      let M : ℕ := 11 ^ (44 * l + 2)
      let r := a % M
      decide (0 < r ∧ r + 10 ^ (45 * l) < M)

/-- Test the normalized product and both block bounds at a binary half-index. -/
def checkUpperBinarySophieHalf (s : ℕ) : Bool :=
  let a := upperBinarySophieA s
  let b := upperBinarySophieB s
  decide ((2 ^ (2 * s) + 1) / 5 = a * b) &&
    (checkSophieBlock s a && checkSophieBlock s b)

private theorem sophie_block_checks_of_true {s a : ℕ} (h : checkSophieBlock s a = true) :
    UpperSophieBlockChecks s a := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hSize, hResidues⟩
  have hBounds : 10 ^ 630 < a ∧ 4 * a ≤ 2 ^ (s + 3) := of_decide_eq_true hSize
  refine ⟨hBounds.1, hBounds.2, ?_⟩
  intro l hl
  have hRange : l ∈ List.range 15 := List.mem_range.mpr (Nat.lt_succ_of_le hl)
  exact of_decide_eq_true (List.all_eq_true.mp hResidues l hRange)

/-- A checked half-index certifies the product and both block bounds. -/
theorem upper_binary_sophie_checks_of_true {s : ℕ} (h : checkUpperBinarySophieHalf s = true) :
    (2 ^ (2 * s) + 1) / 5 = upperBinarySophieA s * upperBinarySophieB s ∧
      UpperSophieBlockChecks s (upperBinarySophieA s) ∧
      UpperSophieBlockChecks s (upperBinarySophieB s) := by
  obtain ⟨hProduct, hBlocks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hBlocks
  exact ⟨of_decide_eq_true hProduct, sophie_block_checks_of_true hA, sophie_block_checks_of_true hB⟩

end OMA.Erdos1052Z11UpperBinarySophieData
