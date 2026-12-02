import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2149

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4500

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(2003, 6982289749), (2011, 198461569), (2017, 8069), (2027, 16217),
   (2029, 8117), (2039, 1995889936829), (2053, 7635989248009), (2063, 52433209),
   (2069, 16553), (2081, 8157521), (2083, 77845877), (2087, 517577),
   (2089, 1241025143053229), (2099, 67169), (2111, 16889), (2113, 25357),
   (2129, 17033), (2131, 230149), (2137, 995656303249), (2143, 20495653)]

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
  decide (s ∈ [2141] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 45).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 2000 150).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained case 2141, every prime half-index from 2000 through 2149
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through2149 {s : ℕ}
    (hLo : 2000 ≤ s) (hHi : s < 2150) (hPrime : s.Prime) :
    s ∈ [2141] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 2000 150 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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

/-- Every prime half-index from 2000 through 2140 has a small normalized eleven seed divisor. -/
theorem eleven_half_has_small_divisor_through2140 {s : ℕ}
    (hLo : 2000 ≤ s) (hHi : s < 2141) (hPrime : s.Prime) :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  rcases eleven_half_has_small_divisor_through2149 hLo (hHi.trans (by decide)) hPrime with hKept | hDivisor
  · have hEq := List.mem_singleton.mp hKept
    omega
  · exact hDivisor

#print axioms eleven_half_has_small_divisor_through2149
#print axioms eleven_half_has_small_divisor_through2140

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2149
