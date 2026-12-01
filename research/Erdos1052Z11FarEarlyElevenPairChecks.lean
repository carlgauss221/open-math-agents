import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11FarEarlyElevenPairChecks

/-- Upper exponents for the successor of the large eleven-seed prime. -/
def earlyElevenRootCap : ℕ → ℕ
  | 838 => 2828
  | 842 => 2842
  | 898 => 3036
  | 914 => 3091
  | 1006 => 3409
  | _ => 0

def farEarlyElevenIndices : List ℕ := [838, 842, 898, 914, 1006]

def farEarlyBinaryIndices : List ℕ :=
  [2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251]

def farEarlyElevenSurvivingPairs : List (ℕ × ℕ) :=
  [(898, 2557), (898, 2591), (898, 2657), (898, 2659),
    (914, 2557), (914, 2591), (914, 2657), (914, 2659),
    (1006, 2557), (1006, 2591), (1006, 2657), (1006, 2659), (1006, 2897)]

private abbrev FarEarlyPairBounds (e s : ℕ) : Prop :=
  s + 2 ≤ earlyElevenRootCap e ∧
  s / 2 + 6 ≤ 7 * e / 4 - 16 ∧
  (2 * s ≤ 379 + (if s = 3041 then 718 else 570) + 5 +
    max (earlyElevenRootCap e + 3)
      (max (earlyElevenRootCap e + 2 + (s / 2 + 6))
        (max (s + 2 + 2 + (7 * e / 4 - 16)) ((7 * e / 4 - 16) + 2 * (s / 2 + 6)))) →
    (e, s) ∈ farEarlyElevenSurvivingPairs)

private theorem far_early_pair_table_checked :
    farEarlyElevenIndices.all (fun e => farEarlyBinaryIndices.all (fun s =>
      decide (2 * s < 3 * (455 + 7 * e / 4) → FarEarlyPairBounds e s))) = true := by
  decide +kernel

/-- For pairs within the relative bound, the supplier weight budget restricts the two indices. -/
theorem far_early_eleven_pair_checks {e s : ℕ}
    (he : e ∈ farEarlyElevenIndices) (hs : s ∈ farEarlyBinaryIndices)
    (hRel : 2 * s < 3 * (455 + 7 * e / 4)) :
    s + 2 ≤ earlyElevenRootCap e ∧
    s / 2 + 6 ≤ 7 * e / 4 - 16 ∧
    (2 * s ≤ 379 + (if s = 3041 then 718 else 570) + 5 +
      max (earlyElevenRootCap e + 3)
        (max (earlyElevenRootCap e + 2 + (s / 2 + 6))
          (max (s + 2 + 2 + (7 * e / 4 - 16)) ((7 * e / 4 - 16) + 2 * (s / 2 + 6)))) →
      (e, s) ∈ farEarlyElevenSurvivingPairs) := by
  have hRow := List.all_eq_true.mp far_early_pair_table_checked e he
  exact (of_decide_eq_true (List.all_eq_true.mp hRow s hs)) hRel

end OMA.Erdos1052Z11FarEarlyElevenPairChecks
