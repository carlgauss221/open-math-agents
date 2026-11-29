import Erdos1052Z11Core45FarSieveTable
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthHighSourceSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open private farWitness from Erdos1052Z11Core45FarSieveTable

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private def extraWitness : ℕ → ℕ
  | 7978400655304405921663 => 3181
  | 10370333805026734743247 => 269
  | 12362803519177547396047 => 383
  | 43055999675683840588621 => 7154920727
  | 57036835927647041087863 => 2953
  | 78425874807727743783607 => 10151
  | 127654410484870494746623 => 91309
  | 143858077314066006063103 => 471769
  | 165925340880427755891967 => 197
  | 175524814416696930276607 => 229
  | _ => 1

private def witness (s : ℕ) : ℕ :=
  let d := farWitness s
  if d = 1 then extraWitness s else d

private def cell (t s : ℕ) : Bool :=
  if 6700000000000000000000 ≤ s ∧ s < 200000000000000000000000 ∧
      ¬ (t = 81018465710462545231 ∧ s = 57036999860165631842623) then
    let d := witness s
    decide (2 ≤ d ∧ d < s ∧ d ∣ s)
  else true

private def row (t a : ℕ) : Bool :=
  if 0 < a then (List.range 4).all fun j => cell t (2 ^ a * 11 ^ j * t - 1) else true

private theorem checked : ∀ b ∈ partners, ∀ t ∈ farCandidates b,
    t < 200000000000000000000 → ∀ a : Fin 12, row t a = true := by
  decide +kernel

/-- The only high-window prime of the specified form is the source of
the distinguished far prime. -/
theorem high_source_cases {b t s a j : ℕ} (hb : b ∈ partners) (ht : t ∈ farCandidates b)
    (htHi : t < 200000000000000000000) (haLo : 1 ≤ a) (haHi : a ≤ 11) (hj : j ≤ 3)
    (hEq : s + 1 = 2 ^ a * 11 ^ j * t)
    (hFloor : 6700000000000000000000 ≤ s) (hUpper : s < 200000000000000000000000)
    (hs : s.Prime) : t = 81018465710462545231 ∧ s = 57036999860165631842623 := by
  have hRow := checked b hb t ht htHi ⟨a, by omega⟩
  change row t a = true at hRow
  simp only [row, if_pos (show 0 < a from haLo)] at hRow
  have hCell := List.all_eq_true.mp hRow j (List.mem_range.mpr (by omega : j < 4))
  change cell t (2 ^ a * 11 ^ j * t - 1) = true at hCell
  rw [← hEq, Nat.add_sub_cancel] at hCell
  by_contra hOutside
  have hCond : 6700000000000000000000 ≤ s ∧ s < 200000000000000000000000 ∧
      ¬ (t = 81018465710462545231 ∧ s = 57036999860165631842623) :=
    ⟨hFloor, hUpper, hOutside⟩
  have hDiv : 2 ≤ witness s ∧ witness s < s ∧ witness s ∣ s :=
    of_decide_eq_true (by simpa only [cell, if_pos hCond] using hCell)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hs

end OMA.Erdos1052Z11FourthHighSourceSieve
