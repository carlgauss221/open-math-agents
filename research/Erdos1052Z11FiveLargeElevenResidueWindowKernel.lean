import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 60000

/-- The two original windows and the near-profile bounds for the sixteen
possible counts of small eleven-seed factors. -/
def elevenResidueBounds : List (ℕ × ℕ) :=
  (2 ^ 4350, 10 ^ 1295) :: (2 ^ 4000, 10 ^ 1179) ::
    (List.range 16).flatMap (fun k =>
      [(2 ^ (2681 + 149*k), 10 ^ (747 + 45*k)),
       (2 ^ (1349 + 149*k), 10 ^ (348 + 45*k))])

private def residueRowCheck (r : ℕ) : Bool :=
  elevenResidueBounds.all fun row => decide (r % row.1 + row.2 < row.1)

private def residueRun : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, r => residueRowCheck r && residueRun len ((121*r) % 2 ^ 4916)

/-- Check a consecutive interval by computing the initial residue and
multiplying successive residues by (11^2). -/
def checkElevenResidueWindow (start width : ℕ) : Bool :=
  residueRun width ((11 : ℕ) ^ (2 * start) % 2 ^ 4916)

private theorem next_residue (t : ℕ) :
    (121 * ((11 : ℕ) ^ (2*t) % 2 ^ 4916)) % 2 ^ 4916 =
      (11 : ℕ) ^ (2 * (t+1)) % 2 ^ 4916 := by
  have h := Nat.ModEq.mul_left 121 (Nat.mod_modEq ((11 : ℕ) ^ (2*t)) (2^4916))
  rw [show 2 * (t+1) = 2 + 2*t by omega, pow_add (11 : ℕ) 2 (2*t)]
  exact h

private theorem row_checked_at {start width i : ℕ}
    (hCheck : checkElevenResidueWindow start width = true) (hi : i < width) :
    residueRowCheck ((11 : ℕ) ^ (2 * (start+i)) % 2 ^ 4916) = true := by
  induction width generalizing start i with
  | zero => omega
  | succ width ih =>
      unfold checkElevenResidueWindow at hCheck
      rw [residueRun] at hCheck
      obtain ⟨hFirst,hRest⟩ := Bool.and_eq_true_iff.mp hCheck
      cases i with
      | zero => simpa only [Nat.add_zero] using hFirst
      | succ i =>
          rw [next_residue] at hRest
          have hNext := ih (start := start + 1) (i := i) hRest (by omega)
          have hIndex : start + 1 + i = start + (i+1) := by omega
          rw [hIndex] at hNext
          exact hNext

private theorem checked_row_bound {r M cap : ℕ} (hChecked : residueRowCheck r = true)
    (hRow : (M,cap) ∈ elevenResidueBounds) : r % M + cap < M := by
  unfold residueRowCheck at hChecked
  exact of_decide_eq_true (List.all_eq_true.mp hChecked (M,cap) hRow)

/-- A checked interval certifies every modulus in the table at every index
in the interval. -/
theorem eleven_residue_of_checked_window {start width i M cap : ℕ}
    (hCheck : checkElevenResidueWindow start width = true) (hi : i < width)
    (hRow : (M,cap) ∈ elevenResidueBounds) (hM : M ∣ 2 ^ 4916) :
    (11 : ℕ) ^ (2 * (start+i)) % M + cap < M := by
  have hChecked := row_checked_at hCheck hi
  have hIneq := checked_row_bound hChecked hRow
  simpa only [Nat.mod_mod_of_dvd _ hM] using hIneq

#print axioms eleven_residue_of_checked_window

end OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues
