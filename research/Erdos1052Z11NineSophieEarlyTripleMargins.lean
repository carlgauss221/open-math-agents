import Erdos1052Z11NestedSophieDivisibility
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NineSophieEarlyTripleMargins

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

private def marginCheck (cp L J u : ℕ) (sign : Bool) : Bool :=
  let R := if sign then sophiePlus u else sophieMinus u
  decide (10 * 11 ^ 3 * 2 ^ cp < R % 11 ^ L ∧
    R % 11 ^ J + 20 * 11 ^ (3 + L - 1) * 2 ^ cp < 11 ^ J)

private def marginWindow (cp L J start length : ℕ) : Bool :=
  (List.range length).all fun i =>
    marginCheck cp L J (start + 2 * i) false && marginCheck cp L J (start + 2 * i) true

private theorem margins_of_window {cp L J start length u : ℕ}
    (hWindow : marginWindow cp L J start length = true) (hStart : Odd start)
    (huLo : start ≤ u) (huHi : u < start + 2 * length) (huOdd : Odd u) (sign : Bool) :
    let R := if sign then sophiePlus u else sophieMinus u
    10 * 11 ^ 3 * 2 ^ cp < R % 11 ^ L ∧
      R % 11 ^ J + 20 * 11 ^ (3 + L - 1) * 2 ^ cp < 11 ^ J := by
  let i := (u - start) / 2
  have hi : i < length := by
    dsimp only [i]
    omega
  have hParityStart := Nat.odd_iff.mp hStart
  have hParityU := Nat.odd_iff.mp huOdd
  have hu : start + 2 * i = u := by
    dsimp only [i]
    omega
  unfold marginWindow at hWindow
  have hBoth : (marginCheck cp L J (start + 2 * i) false &&
      marginCheck cp L J (start + 2 * i) true) = true :=
    List.all_eq_true.mp hWindow i (List.mem_range.mpr hi)
  rw [hu] at hBoth
  obtain ⟨hFalse, hTrue⟩ := Bool.and_eq_true_iff.mp hBoth
  have hMargin : marginCheck cp L J u sign = true := by
    cases sign
    · exact hFalse
    · exact hTrue
  unfold marginCheck at hMargin
  exact of_decide_eq_true hMargin

private theorem lower_checked : marginWindow 465 144 285 2657 66 = true := by decide +kernel
private theorem upper_checked : marginWindow 638 198 398 2789 684 = true := by decide +kernel
private theorem small_cofactor_checked : marginWindow 605 184 375 2657 750 = true := by
  decide +kernel

theorem early_raw_triple_margins_lower {u : ℕ} (huLo : 2657 ≤ u) (huHi : u ≤ 2788)
    (huOdd : Odd u) (sign : Bool) :
    let R := if sign then sophiePlus u else sophieMinus u
    10 * 11 ^ 3 * 2 ^ 465 < R % 11 ^ 144 ∧
      R % 11 ^ 285 + 20 * 11 ^ (3 + 144 - 1) * 2 ^ 465 < 11 ^ 285 :=
  margins_of_window lower_checked (Nat.odd_iff.mpr (by decide)) huLo (by omega) huOdd sign

theorem early_raw_triple_margins_upper {u : ℕ} (huLo : 2789 ≤ u) (huHi : u ≤ 4156)
    (huOdd : Odd u) (sign : Bool) :
    let R := if sign then sophiePlus u else sophieMinus u
    10 * 11 ^ 3 * 2 ^ 638 < R % 11 ^ 198 ∧
      R % 11 ^ 398 + 20 * 11 ^ (3 + 198 - 1) * 2 ^ 638 < 11 ^ 398 :=
  margins_of_window upper_checked (Nat.odd_iff.mpr (by decide)) huLo (by omega) huOdd sign

theorem early_raw_triple_margins_small_cofactor {u : ℕ} (huLo : 2657 ≤ u) (huHi : u ≤ 4156)
    (huOdd : Odd u) (sign : Bool) :
    let R := if sign then sophiePlus u else sophieMinus u
    10 * 11 ^ 3 * 2 ^ 605 < R % 11 ^ 184 ∧
      R % 11 ^ 375 + 20 * 11 ^ (3 + 184 - 1) * 2 ^ 605 < 11 ^ 375 :=
  margins_of_window small_cofactor_checked (Nat.odd_iff.mpr (by decide)) huLo
    (by omega) huOdd sign

#print axioms early_raw_triple_margins_lower
#print axioms early_raw_triple_margins_upper
#print axioms early_raw_triple_margins_small_cofactor

end OMA.Erdos1052Z11NineSophieEarlyTripleMargins
