import Erdos1052Z11ElevenHalfPrimesBelow15369
import Erdos1052Z11ShortDivisorOfCompositeEleven

namespace OMA.Erdos1052Z11FarOneElevenResidueChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 20000

/-- The retained half-indices in the single-nonseed exponent window. -/
def farOneElevenResidueIndices : List ℕ :=
  elevenHalfPrimesBelow15369.filter fun t => decide (1160 ≤ 2 * t ∧ 2 * t ≤ 8888)

private def elevenResidueCheck (t : ℕ) : Bool :=
  decide ((2 : ℕ) ^ 2771 ≤ 2 ^ 4010 - (1 + 11 ^ (2 * t)) % 2 ^ 4010)

private def residueBlocks : List (List ℕ) :=
  ([0, 16, 32, 48, 64, 80, 96, 112, 128, 144] : List ℕ).map
    fun i => (farOneElevenResidueIndices.drop i).take 16

private theorem residue_blocks_complete : residueBlocks.flatten = farOneElevenResidueIndices := by
  decide +kernel

private theorem residue_blocks_checked : residueBlocks.all (fun ts => ts.all elevenResidueCheck) = true := by
  simp only [residueBlocks, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals decide +kernel

theorem far_one_eleven_residue_index_count : farOneElevenResidueIndices.length = 154 := by
  decide +kernel

/-- Every retained index has a residue gap larger than the direct correction. -/
theorem far_one_eleven_residue_gap {t : ℕ} (ht : t ∈ elevenHalfPrimesBelow15369)
    (hLo : 1160 ≤ 2 * t) (hHi : 2 * t ≤ 8888) :
    (2 : ℕ) ^ 2771 ≤ 2 ^ 4010 - (1 + 11 ^ (2 * t)) % 2 ^ 4010 := by
  have hMem : t ∈ farOneElevenResidueIndices :=
    List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hLo, hHi⟩⟩
  have hAll : farOneElevenResidueIndices.all elevenResidueCheck = true := by
    rw [← residue_blocks_complete, List.all_flatten]
    exact residue_blocks_checked
  exact of_decide_eq_true (List.all_eq_true.mp hAll t hMem)

theorem far_one_eleven_residue_gap_of_exponent {e : ℕ}
    (ht : e / 2 ∈ elevenHalfPrimesBelow15369) (he4 : e % 4 = 2)
    (heLo : 1160 ≤ e) (heHi : e ≤ 8888) :
    (2 : ℕ) ^ 2771 ≤ 2 ^ 4010 - (1 + 11 ^ e) % 2 ^ 4010 := by
  have heEq : 2 * (e / 2) = e := by omega
  simpa only [heEq] using far_one_eleven_residue_gap ht (heEq.symm ▸ heLo) (heEq.symm ▸ heHi)

/-- The direct-correction window has a large gap at every possible exponent. -/
theorem core45_far_one_eleven_residue_gap {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 1160 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 8888) :
    (2 : ℕ) ^ 2771 ≤ 2 ^ 4010 - (1 + 11 ^ n.factorization 11) % 2 ^ 4010 := by
  have htPrime : (n.factorization 11 / 2).Prime := by
    by_contra hComposite
    have he := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show n.factorization 11 < 122779 by omega) hComposite).1
    omega
  have ht := core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore
    (show n.factorization 11 < 15369 by omega) htPrime
  exact far_one_eleven_residue_gap_of_exponent ht he4 heLo heHi

#print axioms core45_far_one_eleven_residue_gap
#print axioms far_one_eleven_residue_index_count
#print axioms far_one_eleven_residue_gap_of_exponent

end OMA.Erdos1052Z11FarOneElevenResidueChecks
