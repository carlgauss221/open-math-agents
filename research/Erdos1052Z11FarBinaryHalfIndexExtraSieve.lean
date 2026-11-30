import Erdos1052Z11FarBinaryHalfIndexSieve

namespace OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve

open OMA.Erdos1052Z11FarBinaryHalfIndexSieve
  (binarySurvivors far_sixteen_binary_half_index_survivors)

set_option exponentiation.threshold 9000

private def extraTable : List (ℕ × ℕ) :=
  [(3019, 3034173155873), (3511, 2651916413187229), (3617, 68415036481349),
    (4211, 424385958647713), (4229, 1530937854097)]

/-- The original survivors after removal of the five additional witnessed exclusions. -/
def furtherBinarySurvivors : Finset ℕ := binarySurvivors \ (extraTable.map Prod.fst).toFinset

theorem further_binary_survivors_count : furtherBinarySurvivors.card = 29 := by
  decide +kernel

private def checkFactor (row : ℕ × ℕ) : Bool :=
  decide (1 < row.2 ∧ row.2 < 10 ^ 19 ∧ row.2 ∣ (2 ^ (2 * row.1) + 1) / 5)

private theorem extra_factors_checked : extraTable.all checkFactor = true := by
  decide +kernel

/-- The extended sieve covers the same interval with five fewer survivors. -/
theorem far_sixteen_binary_half_index_further_survivors {s : ℕ}
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s < 4425) :
    s ∈ furtherBinarySurvivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases far_sixteen_binary_half_index_survivors hsPrime hsLo hsHi with hsKeep | hsDvd
  · by_cases hsExtra : s ∈ (extraTable.map Prod.fst).toFinset
    · obtain ⟨row, hRow, hsRow⟩ := List.mem_map.mp (List.mem_toFinset.mp hsExtra)
      have hDvd : 1 < row.2 ∧ row.2 < 10 ^ 19 ∧ row.2 ∣ (2 ^ (2 * row.1) + 1) / 5 :=
        of_decide_eq_true (List.all_eq_true.mp extra_factors_checked row hRow)
      rw [hsRow] at hDvd
      exact Or.inr ⟨row.2, hDvd⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hsKeep, hsExtra⟩)
  · exact Or.inr hsDvd

end OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve
