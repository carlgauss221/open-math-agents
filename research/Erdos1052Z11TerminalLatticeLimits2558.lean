import Erdos1052Z11OddPartBoundsAt2458And2558

namespace OMA.Erdos1052Z11TerminalLatticeLimits2558

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558 oddPartLimit2558)

/-- The bound obtained from the ordered small prefix and the remaining small exteriors. -/
def smallSuccessorProductLimit2558 : ℕ :=
  (5000001 * 10 ^ 31 + 1) ^ 10 * (10 ^ 45 + 1) ^ 4

/-- The bound on the product of the two coefficients from the supply relation. -/
def terminalProductLimit2558 (w : ℕ) : ℕ :=
  4 * elevenSeed2558 / (2 ^ w) ^ 2 + oddPartLimit2558 w

/-- The smaller eleven weight of the two large seed factors, according to the small factor count. -/
def elevenSeedMinLimit2558 (j : ℕ) : ℕ :=
  if j = 0 then 2 else if j = 1 then 45 else 88

/-- The remaining weight assigned to one of the two large eleven-seed factors. -/
def elevenSeedHighWeight2558 (j smallWeight terminalWeight : ℕ) : ℕ :=
  2558 - (1618 + smallWeight + terminalWeight + elevenSeedMinLimit2558 j)

end OMA.Erdos1052Z11TerminalLatticeLimits2558
