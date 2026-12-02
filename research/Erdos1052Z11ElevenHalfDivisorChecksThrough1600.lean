import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1600

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(1523, 62936453), (1531, 1618113901), (1543, 6173), (1549, 92941),
   (1553, 30563041), (1559, 673550299066779700889), (1567, 6269),
   (1571, 8090348369), (1579, 252641), (1583, 4670175623101), (1597, 2323162032481)]

private def validDivisorRow (row : ℕ × ℕ) : Prop :=
  1 < row.2 ∧ (row.2 < 25364273089539473407 ∨ row.2 % 3 ≠ 1) ∧
    row.2 ∣ (1 + 11 ^ (2 * row.1)) / 122

private instance (row : ℕ × ℕ) : Decidable (validDivisorRow row) := by
  unfold validDivisorRow
  infer_instance

private theorem eleven_divisor_rows_checked :
    elevenDivisorRows.all (fun row => decide (validDivisorRow row)) = true := by
  decide +kernel

private def coveredHalfIndex (t : ℕ) : Bool :=
  decide (t = 1499 ∨ t = 1511 ∨ t ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 39).any (fun d => t % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 1499 102).all coveredHalfIndex = true := by
  decide +kernel

/-- All other prime half-indices through 1600 have a small or non-1-mod-3 seed divisor. -/
theorem eleven_half_has_divisor_through1600 {t : ℕ}
    (hLo : 1499 ≤ t) (hHi : t < 1601) (hPrime : t.Prime) :
    t = 1499 ∨ t = 1511 ∨
      ∃ d : ℕ, 1 < d ∧ (d < 25364273089539473407 ∨ d % 3 ≠ 1) ∧
        d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  have hIndex : t ∈ List.range' 1499 102 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  have hCovered := List.all_eq_true.mp eleven_half_indices_checked t hIndex
  rcases Bool.or_eq_true_iff.mp hCovered with hKept | hComposite
  · rcases of_decide_eq_true hKept with hFirst | hSecond | hRows
    · exact Or.inl hFirst
    · exact Or.inr (Or.inl hSecond)
    · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hRows
      exact Or.inr (Or.inr ⟨row.2, of_decide_eq_true
        (List.all_eq_true.mp eleven_divisor_rows_checked row hRow)⟩)
  · obtain ⟨d, hTrial, hMod⟩ := List.any_eq_true.mp hComposite
    obtain ⟨hdLo, hdHi⟩ := List.mem_range'_1.mp hTrial
    have hDiv : d ∣ t := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hMod)
    rcases (Nat.dvd_prime hPrime).mp hDiv with hOne | hSelf <;> omega

#print axioms eleven_half_has_divisor_through1600

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1600
