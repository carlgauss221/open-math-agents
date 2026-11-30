import Erdos1052Z11SixLargeNormalizedElevenChain
import Erdos1052Z11SixLargeBinaryBound
import Erdos1052Z11ElevenChainResidueRowsA
import Erdos1052Z11ElevenChainResidueRowsB
import Erdos1052Z11ElevenChainResidueRowsC
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11SixLargeRelativeElevenBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_normalized_eleven_chain_at_six_large)
open OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge (core45_eleven_ge_838_at_six_large)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11ElevenChainResidueNumeric
  (elevenChainWindowRow eleven_chain_window_rows_0_360 eleven_chain_window_rows_360_720
    eleven_chain_window_rows_720_1079)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

private theorem eleven_residue_at_exponent {e : ℕ} (heLo : 838 ≤ e) (heHi : e < 5154)
    (he4 : e % 4 = 2) :
    let M := (2 : ℕ) ^ (7 * e / 4 - 15)
    let Y := (1 + 11 ^ e) / 122
    let B := (Y + M - 5) / (M - 4)
    5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let i := (e - 838) / 4
  have heEq : 838 + 4 * i = e := by dsimp only [i]; omega
  have hi : i < 1079 := by omega
  have hRow : elevenChainWindowRow i := by
    by_cases hA : i < 360
    · exact eleven_chain_window_rows_0_360 hA
    by_cases hB : i < 720
    · exact eleven_chain_window_rows_360_720 (by omega) hB
    · exact eleven_chain_window_rows_720_1079 (by omega) hi
  simpa only [elevenChainWindowRow, heEq] using hRow

/-- Up to eighteen exterior simple primes and six above `10 ^ 45` force
an upper bound on the binary exponent relative to the eleven exponent. -/
theorem core45_m_lt_relative_eleven_bound_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n < 3 * (455 + 7 * n.factorization 11 / 4) := by
  dsimp only
  intro hCount hG
  let m := padicValNat 2 n
  let e := n.factorization 11
  change m < 3 * (455 + 7 * e / 4)
  by_contra! hNot
  have heLo : 838 ≤ e := core45_eleven_ge_838_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have heHi : e < 5154 := by omega
  have hmHigh : 5712 ≤ m := by omega
  obtain ⟨r, _, y, _, hy, hChain, hrWeight⟩ :=
    core45_normalized_eleven_chain_at_six_large h hS hm4 he4 hb hCore hmHigh hCount hG
  obtain ⟨hM, hYPos, hYBound, hYResidue⟩ := eleven_residue_at_exponent heLo heHi he4
  have hr : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ r + 1 :=
    (pow_dvd_pow 2 (show 7 * e / 4 - 15 ≤ m / 3 - 470 from by omega)).trans hrWeight
  exact no_terminal_of_chain_of_residue hM hr hYPos hYBound hYResidue hy hChain

#print axioms eleven_residue_at_exponent
#print axioms core45_m_lt_relative_eleven_bound_at_six_large

end OMA.Erdos1052Z11SixLargeRelativeElevenBound
