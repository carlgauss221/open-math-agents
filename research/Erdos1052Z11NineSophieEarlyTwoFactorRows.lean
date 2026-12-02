import Erdos1052Z11EarlyBinarySophieComposites
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieEarlyTwoFactorRows

open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

private def factorRowCheck (u : ℕ) (sign : Bool) : Bool :=
  let Q := if sign then plusBlock u else minusBlock u
  let M : ℕ := 11 ^ 410
  let p := (M - Q % M) % M
  decide (Q < (M - 1) * M ∧ 0 < p ∧ Q % p ≠ 0)

private theorem rows_checked :
    (List.range 66).all (fun i => factorRowCheck (2657 + 2 * i) false &&
      factorRowCheck (2657 + 2 * i) true) = true := by
  decide +kernel

theorem early_sophie_two_factor_row {u : ℕ} (huLo : 2657 ≤ u) (huHi : u ≤ 2788)
    (huOdd : Odd u) (sign : Bool) :
    let Q := if sign then plusBlock u else minusBlock u
    let M : ℕ := 11 ^ 410
    let p := (M - Q % M) % M
    Q < (M - 1) * M ∧ 0 < p ∧ Q % p ≠ 0 := by
  let i := (u - 2657) / 2
  have hi : i < 66 := by
    dsimp only [i]
    omega
  have hParity := Nat.odd_iff.mp huOdd
  have hu : 2657 + 2 * i = u := by
    dsimp only [i]
    omega
  have hBoth : (factorRowCheck (2657 + 2 * i) false &&
      factorRowCheck (2657 + 2 * i) true) = true :=
    List.all_eq_true.mp rows_checked i (List.mem_range.mpr hi)
  rw [hu] at hBoth
  obtain ⟨hFalse, hTrue⟩ := Bool.and_eq_true_iff.mp hBoth
  have hRow : factorRowCheck u sign = true := by
    cases sign
    · exact hFalse
    · exact hTrue
  unfold factorRowCheck at hRow
  exact of_decide_eq_true hRow

#print axioms early_sophie_two_factor_row

end OMA.Erdos1052Z11NineSophieEarlyTwoFactorRows
