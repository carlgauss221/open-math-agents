import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1782

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(1609, 1525333), (1613, 943420376021), (1619, 77713), (1627, 143177),
   (1637, 3509729), (1657, 26513), (1663, 957889), (1667, 3660733),
   (1693, 161309041), (1697, 13577), (1709, 34842418961621), (1721, 34421),
   (1723, 16633497401), (1741, 5159140121), (1753, 7013), (1759, 49253),
   (1777, 28433)]

private def validDivisorRow (row : ℕ × ℕ) : Prop :=
  1 < row.2 ∧ row.2 < 25364273089539473407 ∧
    row.2 ∣ (1 + 11 ^ (2 * row.1)) / 122

private instance (row : ℕ × ℕ) : Decidable (validDivisorRow row) := by
  unfold validDivisorRow
  infer_instance

private theorem eleven_divisor_rows_checked :
    elevenDivisorRows.all (fun row => decide (validDivisorRow row)) = true := by
  decide +kernel

private def coveredHalfIndex (s : ℕ) : Bool :=
  decide (s ∈ [1601, 1607, 1621, 1669, 1699, 1733, 1747] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 41).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 1601 182).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from seven retained cases, every prime half-index from 1601 through 1782
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through1782 {s : ℕ}
    (hLo : 1601 ≤ s) (hHi : s < 1783) (hPrime : s.Prime) :
    s ∈ [1601, 1607, 1621, 1669, 1699, 1733, 1747] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 1601 182 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  have hCovered := List.all_eq_true.mp eleven_half_indices_checked s hIndex
  rcases Bool.or_eq_true_iff.mp hCovered with hRetained | hComposite
  · rcases of_decide_eq_true hRetained with hKept | hRows
    · exact Or.inl hKept
    · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hRows
      exact Or.inr ⟨row.2, of_decide_eq_true
        (List.all_eq_true.mp eleven_divisor_rows_checked row hRow)⟩
  · obtain ⟨d, hTrial, hMod⟩ := List.any_eq_true.mp hComposite
    obtain ⟨hdLo, hdHi⟩ := List.mem_range'_1.mp hTrial
    have hDiv : d ∣ s := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hMod)
    rcases (Nat.dvd_prime hPrime).mp hDiv with hOne | hSelf <;> omega

#print axioms eleven_half_has_small_divisor_through1782

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1782
