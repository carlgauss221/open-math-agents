import Erdos1052Z11HighElevenSeedSuccessorEarly

namespace OMA.Erdos1052Z11DividedLatticeDataEarly

def earlyElevenSeed (e : ℕ) : ℕ := (1 + 11 ^ e) / 122

def earlyTerminalSeedQuotient (e w : ℕ) : ℕ := earlyElevenSeed e / 2 ^ w

def earlyTerminalSeedRemainder (e w : ℕ) : ℕ := earlyElevenSeed e % 2 ^ w

def earlyTerminalOddPartCap (e w : ℕ) : ℕ :=
  (2 * earlyElevenSeed e / (2 ^ w - earlyTerminalSeedRemainder e w) + 1) / 2 ^ w

def earlyTerminalCorrectionProductCap (e w : ℕ) : ℕ :=
  4 * earlyElevenSeed e / (2 ^ w) ^ 2 + earlyTerminalOddPartCap e w

def earlyTerminalCorrectionResidue (e w lo : ℕ) : ℕ :=
  (11 ^ lo - earlyTerminalSeedQuotient e w % 11 ^ lo) % 11 ^ lo

def earlyTerminalDividedQuotient (e w lo : ℕ) : ℕ :=
  (earlyTerminalSeedQuotient e w + earlyTerminalCorrectionResidue e w lo) / 11 ^ lo

end OMA.Erdos1052Z11DividedLatticeDataEarly
