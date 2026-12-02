import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2299

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(2153, 155017), (2161, 2885096331617), (2213, 79669), (2221, 719772797),
   (2237, 145349379233), (2239, 40499033), (2243, 1037234977), (2251, 36017),
   (2267, 426197), (2269, 7512855524137211737), (2273, 10404884801), (2281, 168775753),
   (2287, 146369), (2293, 9173)]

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
  decide (s ∈ [2179, 2203, 2207, 2297] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 46).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 2150 150).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from four retained cases, every prime half-index from 2150 through 2299
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through2299 {s : ℕ}
    (hLo : 2150 ≤ s) (hHi : s < 2300) (hPrime : s.Prime) :
    s ∈ [2179, 2203, 2207, 2297] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 2150 150 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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

/-- Every prime half-index from 2150 through 2178 has a small normalized eleven seed divisor. -/
theorem eleven_half_has_small_divisor_through2178 {s : ℕ}
    (hLo : 2150 ≤ s) (hHi : s < 2179) (hPrime : s.Prime) :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  rcases eleven_half_has_small_divisor_through2299 hLo (hHi.trans (by decide)) hPrime with hKept | hDivisor
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hKept
    omega
  · exact hDivisor

#print axioms eleven_half_has_small_divisor_through2299
#print axioms eleven_half_has_small_divisor_through2178

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2299
