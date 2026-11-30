import Erdos1052Z11NearExactTenSixthWindowExclusion
import Erdos1052Z11NearExactTenSixthExceptionData

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSixthThresholds (FifthCutoffRow exceptionPrefixes)
open OMA.Erdos1052Z11NearExactTenSixthWindowExclusion (fifthWindowEmpty)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def windowCheck (b c : ℕ) (row : FifthCutoffRow) : Bool :=
  fifthWindowEmpty b c row.p row.q row.r row.s (max row.s row.floor) row.critical

def blockCheck (b c i : ℕ) : Bool :=
  (((exceptionPrefixes b c).drop (i * 32)).take 32).all (windowCheck b c)

theorem list_all_of_blocks {α : Type*} {n : ℕ} {xs : List α} {f : α → Bool}
    (hLength : xs.length ≤ n * 32)
    (hBlock : ∀ i < n, ((xs.drop (i * 32)).take 32).all f = true) :
    xs.all f = true := by
  induction n generalizing xs with
  | zero =>
    have hEmpty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hEmpty]
  | succ n ih =>
    have hInitial : (xs.take 32).all f = true := by simpa using hBlock 0 (Nat.succ_pos n)
    have hLength' : (xs.drop 32).length ≤ n * 32 := by
      rw [List.length_drop]
      omega
    have hRest : (xs.drop 32).all f = true := ih hLength' (by
      intro i hi
      have hNext := hBlock (i + 1) (Nat.succ_lt_succ hi)
      simpa only [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm] using hNext)
    calc
      xs.all f = ((xs.take 32 ++ xs.drop 32).all f) := by rw [List.take_append_drop]
      _ = true := by
        rw [List.all_append, hInitial, hRest]
        rfl

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
