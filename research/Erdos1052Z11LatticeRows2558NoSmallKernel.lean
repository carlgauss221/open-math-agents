import Erdos1052Z11TerminalLatticeLimits2558
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs

namespace OMA.Erdos1052Z11LatticeRows2558NoSmall

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558 oddPartLimit2558)
open OMA.Erdos1052Z11TerminalLatticeLimits2558
  (smallSuccessorProductLimit2558 terminalProductLimit2558 elevenSeedHighWeight2558)

structure NoSmallLatticeBand2558 where
  lo : ℕ
  hi : ℕ
  l : ℤ
  a : ℤ
  b : ℤ

structure NoSmallLatticeRow2558 where
  w : ℕ
  u : ℕ
  v : ℕ
  bands : List NoSmallLatticeBand2558

/-- The weight bounds and residue gap that apply to the entire row. -/
def NoSmallLatticeBoundsValid2558 (row : NoSmallLatticeRow2558) : Prop :=
  let H : ℤ := (elevenSeed2558 / 2 ^ row.w : ℕ)
  let V : ℤ := terminalProductLimit2558 row.w
  let M : ℤ := 11 ^ elevenSeedHighWeight2558 0 row.u row.v
  0 < elevenSeed2558 % 2 ^ row.w ∧
    smallSuccessorProductLimit2558 < 2 ^ (4930 - row.w) * 11 ^ (row.u + 1) ∧
    oddPartLimit2558 row.w < 11 ^ (row.v + 1) ∧ V < (-H) % M

instance (row : NoSmallLatticeRow2558) : Decidable (NoSmallLatticeBoundsValid2558 row) := by
  unfold NoSmallLatticeBoundsValid2558
  infer_instance

/-- The signed lattice certificate on one interval of odd parts. -/
def NoSmallLatticeBandValid2558 (row : NoSmallLatticeRow2558)
    (band : NoSmallLatticeBand2558) : Prop :=
  let H : ℤ := (elevenSeed2558 / 2 ^ row.w : ℕ)
  let R : ℤ := (elevenSeed2558 % 2 ^ row.w : ℕ)
  let V : ℤ := terminalProductLimit2558 row.w
  let M : ℤ := 11 ^ elevenSeedHighWeight2558 0 row.u row.v
  let bound := band.l * (terminalProductLimit2558 row.w / band.lo : ℕ) +
    |band.a| * V + |band.b| * band.hi
  let target := (band.l * H) % M
  0 < band.lo ∧ band.lo ≤ band.hi ∧ 0 < band.l ∧
    Int.ModEq M (band.l * 2 ^ row.w) band.a ∧
    Int.ModEq M (band.l * (1 - R)) band.b ∧
    bound < target ∧ target + bound < M

instance (row : NoSmallLatticeRow2558) (band : NoSmallLatticeBand2558) :
    Decidable (NoSmallLatticeBandValid2558 row band) := by
  unfold NoSmallLatticeBandValid2558
  infer_instance

/-- Partition the closed interval from the current lower endpoint to the
odd part bound of the row. -/
def checkNoSmallLatticeBands2558 (row : NoSmallLatticeRow2558) :
    ℕ → List NoSmallLatticeBand2558 → Bool
  | lower, [] => decide (lower = oddPartLimit2558 row.w + 1)
  | lower, band :: rest =>
      decide (band.lo = lower ∧ NoSmallLatticeBandValid2558 row band) &&
        checkNoSmallLatticeBands2558 row (band.hi + 1) rest

def checkNoSmallLatticeRow2558 (row : NoSmallLatticeRow2558) : Bool :=
  decide (NoSmallLatticeBoundsValid2558 row) && checkNoSmallLatticeBands2558 row 1 row.bands

end OMA.Erdos1052Z11LatticeRows2558NoSmall
