import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2499

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(2309, 184721), (2311, 138661), (2333, 16810161347933), (2339, 7073137),
   (2341, 13940271077), (2347, 12685863581), (2351, 394969), (2357, 234587497),
   (2377, 1128561569), (2381, 219053), (2383, 9533), (2389, 131801919102180721),
   (2393, 638069521), (2399, 28789), (2411, 48221), (2417, 9449740249693),
   (2423, 33776621), (2437, 36028609), (2441, 146928673), (2447, 11381398309),
   (2459, 21515817217), (2467, 601949)]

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
  decide (s ∈ [2371, 2473, 2477] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 48).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 2300 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from three retained cases, every prime half-index from 2300 through 2499
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through2499 {s : ℕ}
    (hLo : 2300 ≤ s) (hHi : s < 2500) (hPrime : s.Prime) :
    s ∈ [2371, 2473, 2477] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 2300 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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

#print axioms eleven_half_has_small_divisor_through2499

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2499
