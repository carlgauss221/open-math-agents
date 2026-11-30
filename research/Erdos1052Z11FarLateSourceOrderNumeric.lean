import Erdos1052Z11EighthSourceSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLateSourceOrderNumeric

open private earlierTable pairTable from Erdos1052Z11EighthSourceSieve

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def indexProduct : ℕ := 46806701023081

def excludesOrder (p : ℕ) : Bool :=
  if (p - 1) % 4 = 0 then decide (Nat.gcd (p - 1) indexProduct = 1) else true

def modularProduct (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * x % indexProduct) 1

def orderFactor (p : ℕ) : ℕ :=
  if p < 18 * 10 ^ 28 ∧ (p - 1) % 4 = 0 then p - 1 else 1

def checkBelow (xs : List ℕ) : Bool :=
  decide (Nat.gcd (modularProduct (xs.map orderFactor)) indexProduct = 1)

theorem eighth_checks :
    pairTable.all (fun pair => decide (5 < pair.2) && excludesOrder pair.2) = true := by
  decide +kernel

theorem early_checks (j : Fin 9) :
    checkBelow (earlierTable.map (fun d => 2 * 11 ^ j.val * d - 1)) = true := by
  fin_cases j <;> decide +kernel

theorem after_eighth_checks (j : Fin 9) :
    checkBelow (pairTable.map (fun pair => 2 * 11 ^ j.val * pair.2 - 1)) = true := by
  fin_cases j <;> decide +kernel

theorem mixed_checks :
    checkBelow (earlierTable.map (fun d => 2 * d * 907039141 - 1)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarLateSourceOrderNumeric
