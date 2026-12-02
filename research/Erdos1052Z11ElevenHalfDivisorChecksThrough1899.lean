import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1899

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(1783, 21397), (1787, 8743998293), (1789, 50093), (1801, 985114971685973),
   (1811, 344865109), (1823, 517733), (1831, 14746888649), (1847, 125597),
   (1867, 655576147069), (1871, 22453), (1877, 2474103733), (1879, 22549)]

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
  decide (s ∈ [1861, 1873, 1889] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 42).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 1783 117).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from three retained cases, every prime half-index from 1783 through 1899
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through1899 {s : ℕ}
    (hLo : 1783 ≤ s) (hHi : s < 1900) (hPrime : s.Prime) :
    s ∈ [1861, 1873, 1889] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 1783 117 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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

#print axioms eleven_half_has_small_divisor_through1899

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough1899
