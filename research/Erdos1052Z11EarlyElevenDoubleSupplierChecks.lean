import Erdos1052Z11FarEarlyElevenPairChecks

namespace OMA.Erdos1052Z11EarlyElevenDoubleSupplierChecks

open OMA.Erdos1052Z11FarEarlyElevenPairChecks (earlyElevenRootCap farEarlyElevenSurvivingPairs)

set_option exponentiation.threshold 4000

/-- The normalized eleven seeds in the surviving window have residues
separated from both endpoints of the interval modulo `2 ^ 1000`. -/
theorem early_eleven_double_supplier_residues {e : ℕ} (he : e = 898 ∨ e = 914 ∨ e = 1006) :
    let Y : ℕ := (1 + 11 ^ e) / 122
    16 * Y ≤ 2 ^ (2876 + 750) ∧
      2 ^ 750 < Y % 2 ^ 1000 ∧ Y % 2 ^ 1000 + 2 ^ 750 < 2 ^ 1000 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

/-- The improved supplier weight budget leaves four pairs in the far window. -/
theorem far_early_eleven_four_pairs_of_budget {e s : ℕ}
    (hPair : (e, s) ∈ farEarlyElevenSurvivingPairs)
    (hWeight : 2 * s ≤ 954 + max (earlyElevenRootCap e + 3)
      (max (2875 + (s / 2 + 6))
        (max (s + 2 + 2 + (7 * e / 4 - 16)) ((7 * e / 4 - 16) + 2 * (s / 2 + 6))))) :
    e = 1006 ∧ s ∈ ([2557, 2591, 2657, 2659] : List ℕ) := by
  have hCheck : farEarlyElevenSurvivingPairs.all (fun (e, s) =>
      decide (2 * s ≤ 954 + max (earlyElevenRootCap e + 3)
        (max (2875 + (s / 2 + 6))
          (max (s + 2 + 2 + (7 * e / 4 - 16)) ((7 * e / 4 - 16) + 2 * (s / 2 + 6)))) →
        e = 1006 ∧ s ∈ ([2557, 2591, 2657, 2659] : List ℕ))) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck (e, s) hPair)) hWeight

#print axioms early_eleven_double_supplier_residues
#print axioms far_early_eleven_four_pairs_of_budget

end OMA.Erdos1052Z11EarlyElevenDoubleSupplierChecks
