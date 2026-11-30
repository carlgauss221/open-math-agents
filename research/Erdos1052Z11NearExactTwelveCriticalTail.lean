import Erdos1052Z11NearExactTwelveFifthThresholds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveCriticalTail

open OMA.Erdos1052Z11NearFourthThresholds (criticalLower threshold_bounds_of_critical)
open OMA.Erdos1052Z11NearFifthThresholds (scaled_lt_of_threshold_le)
open OMA.Erdos1052Z11NearExactTenSeedCuts (threshold_le_of_extend)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private ordered_tail_threshold from Erdos1052Z11NearExactTwelveFifthThresholds

/-- Inspect the final window only when every earlier choice lies below the
scaled critical value for its remaining ordered suffix. -/
def criticalTailCondition (k : ℕ) (R : ℕ × ℕ) : List ℕ → Prop
  | [] => True
  | [x] => criticalLower R k < x
  | x :: y :: tail =>
      x ≤ scaledCritical R k (tail.length + 2) →
        criticalTailCondition k (extendProducts R x) (y :: tail)

private theorem initial_threshold_le_fold {R : ℕ × ℕ} {xs : List ℕ}
    (h : (xs.foldl extendProducts R).1 < 2 * (xs.foldl extendProducts R).2) :
    R.1 < 2 * R.2 ∧ lowerThreshold R ≤ lowerThreshold (xs.foldl extendProducts R) := by
  induction xs generalizing R with
  | nil => exact ⟨h, le_rfl⟩
  | cons x xs ih =>
    obtain ⟨hProper,hEarlier⟩ := ih h (R := extendProducts R x)
    obtain ⟨hR,hT⟩ := threshold_le_of_extend hProper
    exact ⟨hR,hT.trans hEarlier⟩

/-- For increasing choices a large earlier choice controls the whole suffix.
Otherwise the last strict critical cut gives the desired threshold. -/
theorem threshold_le_of_critical_tail {R : ℕ × ℕ} {k : ℕ} {xs : List ℕ}
    (hProper : (xs.dropLast.foldl extendProducts R).1 <
      2 * (xs.dropLast.foldl extendProducts R).2)
    (hBound : lowerThreshold (xs.dropLast.foldl extendProducts R) ≤ k)
    (hOrder : xs.Pairwise (· < ·)) (hCritical : criticalTailCondition k R xs) :
    lowerThreshold (xs.foldl extendProducts R) ≤ k := by
  induction xs generalizing R with
  | nil => exact hBound
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hScale := scaled_lt_of_threshold_le hProper hBound
      have hDen : 0 < R.2 := by
        change R.1 < 2 * R.2 at hProper
        exact Nat.pos_of_ne_zero fun h => by simp [h] at hProper
      change criticalLower R k < x at hCritical
      exact (threshold_bounds_of_critical hDen hScale (Nat.zero_le _)
        ((Nat.zero_le _).trans_lt hCritical) hCritical).2.2.2
    | cons y tail =>
      change ((y :: tail).dropLast.foldl extendProducts (extendProducts R x)).1 <
        2 * ((y :: tail).dropLast.foldl extendProducts (extendProducts R x)).2 at hProper
      change lowerThreshold ((y :: tail).dropLast.foldl extendProducts (extendProducts R x)) ≤ k at hBound
      have hPrefixProper :
          ((x :: y :: tail).dropLast.foldl extendProducts R).1 <
          2 * ((x :: y :: tail).dropLast.foldl extendProducts R).2 := hProper
      obtain ⟨hBase,hT⟩ := initial_threshold_le_fold hPrefixProper
      have hScale := scaled_lt_of_threshold_le hBase (hT.trans hBound)
      by_cases hSmall : x ≤ scaledCritical R k (tail.length + 2)
      · exact ih hProper hBound (List.pairwise_cons.mp hOrder).2 (hCritical hSmall)
      · have hLarge : scaledCritical R k ((y :: tail).length + 1) < x := by
          simpa [Nat.add_assoc] using lt_of_not_ge hSmall
        exact ordered_tail_threshold hScale hLarge hOrder

end OMA.Erdos1052Z11NearExactTwelveCriticalTail
