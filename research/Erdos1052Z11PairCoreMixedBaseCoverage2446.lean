import Erdos1052Z11PairCoreMixedBaseCoverage2446Part00
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part01
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part02
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part03
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part04
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part05
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part06
import Erdos1052Z11PairCoreMixedBaseCoverage2446Part07

namespace OMA.Erdos1052Z11PairCoreSuccessorData2446

open OMA.Erdos1052Z11FourCoreSuccessorData2446 (fourCoreExteriorLimit2446 fourCoreExteriorPrimes2446)

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

private theorem pairCoreMixedBlocksExact2446 :
    pairCoreMixedFor2446 pairCoreMixedExteriorBlocks2446.flatten = pairCoreMixedBases2446 := by
  have hAppend (ps qs : List ℕ) :
      pairCoreMixedFor2446 (ps ++ qs) = pairCoreMixedFor2446 ps ++ pairCoreMixedFor2446 qs :=
    List.flatMap_append
  simp only [pairCoreMixedExteriorBlocks2446, pairCoreMixedBases2446, pairCoreMixedBaseBlocks2446,
    List.flatten_cons, List.flatten_nil, List.append_nil, hAppend,
    pairCoreMixedBlock0Exact2446, pairCoreMixedBlock1Exact2446, pairCoreMixedBlock2Exact2446, pairCoreMixedBlock3Exact2446,
    pairCoreMixedBlock4Exact2446, pairCoreMixedBlock5Exact2446, pairCoreMixedBlock6Exact2446, pairCoreMixedBlock7Exact2446,
    pairCoreMixedBlock8Exact2446, pairCoreMixedBlock9Exact2446, pairCoreMixedBlock10Exact2446, pairCoreMixedBlock11Exact2446,
    pairCoreMixedBlock12Exact2446, pairCoreMixedBlock13Exact2446, pairCoreMixedBlock14Exact2446, pairCoreMixedBlock15Exact2446,
    pairCoreMixedBlock16Exact2446, pairCoreMixedBlock17Exact2446, pairCoreMixedBlock18Exact2446, pairCoreMixedBlock19Exact2446,
    pairCoreMixedBlock20Exact2446, pairCoreMixedBlock21Exact2446, pairCoreMixedBlock22Exact2446, pairCoreMixedBlock23Exact2446,
    pairCoreMixedBlock24Exact2446, pairCoreMixedBlock25Exact2446, pairCoreMixedBlock26Exact2446, pairCoreMixedBlock27Exact2446,
    pairCoreMixedBlock28Exact2446, pairCoreMixedBlock29Exact2446, pairCoreMixedBlock30Exact2446, pairCoreMixedBlock31Exact2446,
    pairCoreMixedBlock32Exact2446, pairCoreMixedBlock33Exact2446, pairCoreMixedBlock34Exact2446, pairCoreMixedBlock35Exact2446,
    pairCoreMixedBlock36Exact2446, pairCoreMixedBlock37Exact2446, pairCoreMixedBlock38Exact2446, pairCoreMixedBlock39Exact2446,
    pairCoreMixedBlock40Exact2446, pairCoreMixedBlock41Exact2446, pairCoreMixedBlock42Exact2446, pairCoreMixedBlock43Exact2446,
    pairCoreMixedBlock44Exact2446, pairCoreMixedBlock45Exact2446, pairCoreMixedBlock46Exact2446, pairCoreMixedBlock47Exact2446,
    pairCoreMixedBlock48Exact2446, pairCoreMixedBlock49Exact2446, pairCoreMixedBlock50Exact2446, pairCoreMixedBlock51Exact2446,
    pairCoreMixedBlock52Exact2446, pairCoreMixedBlock53Exact2446, pairCoreMixedBlock54Exact2446, pairCoreMixedBlock55Exact2446,
    pairCoreMixedBlock56Exact2446]

private theorem pairCoreMixedExteriorPrefix2446 :
    pairCoreMixedExteriorBlocks2446.flatten = fourCoreExteriorPrimes2446.take 907 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem pairCoreMixedExteriorSuffix2446 :
    ((fourCoreExteriorPrimes2446.drop 907).all fun p => decide (pairCoreExteriorLimit2446 / 907039141 < p)) = true := by
  decide +kernel

/-- A bounded exterior times a free multiplier uses an exterior within the previous catalogue. -/
theorem pair_core_mixed_exterior_bound2446 {d f : ℕ} (hf : f ∈ pairCoreFreeMultipliers2446)
    (hBound : d * f ≤ pairCoreExteriorLimit2446) :
    d ≤ fourCoreExteriorLimit2446 := by
  have hdSmall : d ≤ pairCoreExteriorLimit2446 / 907039141 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (907039141 : ℕ))).2
      ((Nat.mul_le_mul_left d (pair_core_free_multiplier_floor2446 hf)).trans hBound)
  exact hdSmall.trans (by decide +kernel)

/-- The mixed list contains every bounded product from the eligible exterior prefix. -/
theorem pair_core_terminal_base_of_mixed2446 {d f : ℕ} (hd : d ∈ fourCoreExteriorPrimes2446)
    (hf : f ∈ pairCoreFreeMultipliers2446) (hBound : d * f ≤ pairCoreExteriorLimit2446) :
    d * f ∈ pairCoreTerminalBases2446 := by
  have hdSmall : d ≤ pairCoreExteriorLimit2446 / 907039141 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (907039141 : ℕ))).2
      ((Nat.mul_le_mul_left d (pair_core_free_multiplier_floor2446 hf)).trans hBound)
  have hdSplit : d ∈ fourCoreExteriorPrimes2446.take 907 ∨ d ∈ fourCoreExteriorPrimes2446.drop 907 :=
    List.mem_append.mp (List.take_append_drop 907 fourCoreExteriorPrimes2446 ▸ hd)
  have hdPrefix := hdSplit.resolve_right fun hdTail =>
    (of_decide_eq_true (List.all_eq_true.mp pairCoreMixedExteriorSuffix2446 d hdTail)).not_ge hdSmall
  have hdEligible : d ∈ pairCoreMixedExteriorBlocks2446.flatten := by
    rw [pairCoreMixedExteriorPrefix2446]
    exact hdPrefix
  have hProduct : d * f ∈ pairCoreMixedBases2446 := by
    rw [← pairCoreMixedBlocksExact2446]
    exact List.mem_flatMap.mpr ⟨d, hdEligible, List.mem_filterMap.mpr ⟨f, hf, by simp [hBound]⟩⟩
  simp only [pairCoreTerminalBases2446, List.mem_append]
  tauto

#print axioms pair_core_terminal_base_of_mixed2446

end OMA.Erdos1052Z11PairCoreSuccessorData2446
