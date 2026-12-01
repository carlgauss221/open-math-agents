import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior00
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior01
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior02
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior03
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior04
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior05
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446Exterior06
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed00
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed01
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed02
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed03
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed04
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed05
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed06
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446SmallMixed07
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446OtherMixed00
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446OtherMixed01
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446OtherMixed02
import Erdos1052Z11FourCoreSuccessorBaseCoverage2446OtherMixed03

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

private theorem mixedBlock0 : (fourCoreExteriorTreeBlock0.toList.all fourCoreMixedBaseCovered) = true := by
  have hParts : fourCoreExteriorTreeBlock0.toList =
      ((fourCoreExteriorTreeBlock0.toList.drop 0).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 50).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 100).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 150).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 200).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 250).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 300).take 50) ++
        ((fourCoreExteriorTreeBlock0.toList.drop 350).take 50) := by decide +kernel
  conv_lhs => rw [hParts]
  simp only [List.all_append, mixedBlock0Part0, mixedBlock0Part1, mixedBlock0Part2, mixedBlock0Part3, mixedBlock0Part4, mixedBlock0Part5, mixedBlock0Part6, mixedBlock0Part7, Bool.and_self]

private theorem mixedBlock1 : (fourCoreExteriorTreeBlock1.toList.all fourCoreMixedBaseCovered) = true := by
  have hParts : fourCoreExteriorTreeBlock1.toList =
      ((fourCoreExteriorTreeBlock1.toList.drop 0).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 50).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 100).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 150).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 200).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 250).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 300).take 50) ++
        ((fourCoreExteriorTreeBlock1.toList.drop 350).take 50) := by decide +kernel
  conv_lhs => rw [hParts]
  simp only [List.all_append, mixedBlock1Part0, mixedBlock1Part1, mixedBlock1Part2, mixedBlock1Part3, mixedBlock1Part4, mixedBlock1Part5, mixedBlock1Part6, mixedBlock1Part7, Bool.and_self]

private theorem exteriorBasesCovered : (fourCoreExteriorPrimes2446.all fourCoreTerminalBaseTree2446.contains) = true := by
  simp only [fourCoreExteriorPrimes2446, fourCoreExteriorTree2446, CoreTree.toList, List.all_append,
    exteriorBlock0, exteriorBlock1, exteriorBlock2, exteriorBlock3, exteriorBlock4, exteriorBlock5, exteriorBlock6,
    exteriorBlock7, exteriorBlock8, exteriorBlock9, exteriorBlock10, exteriorBlock11, exteriorBlock12, exteriorBlock13,
    exteriorBlock14, exteriorBlock15, exteriorBlock16, exteriorBlock17, exteriorBlock18, exteriorBlock19, exteriorBlock20, Bool.and_self]

private theorem mixedBasesCovered : (fourCoreExteriorPrimes2446.all fourCoreMixedBaseCovered) = true := by
  simp only [fourCoreExteriorPrimes2446, fourCoreExteriorTree2446, CoreTree.toList, List.all_append,
    mixedBlock0, mixedBlock1, mixedBlock2, mixedBlock3, mixedBlock4, mixedBlock5, mixedBlock6,
    mixedBlock7, mixedBlock8, mixedBlock9, mixedBlock10, mixedBlock11, mixedBlock12, mixedBlock13,
    mixedBlock14, mixedBlock15, mixedBlock16, mixedBlock17, mixedBlock18, mixedBlock19, mixedBlock20, Bool.and_self]
theorem four_core_terminal_base_of_exterior2446 {A : ℕ} (hA : A ∈ fourCoreExteriorPrimes2446) :
    A ∈ fourCoreTerminalBases2446 := by
  exact CoreTree.mem_of_contains (List.all_eq_true.mp exteriorBasesCovered A hA)

theorem four_core_terminal_base_of_mixed2446 {d f : ℕ} (hd : d ∈ fourCoreExteriorPrimes2446)
    (hf : f ∈ fourCoreFreePrimes2446) (hBound : d * f ≤ fourCoreExteriorLimit2446) :
    d * f ∈ fourCoreTerminalBases2446 := by
  have hfFloor : 907039141 ≤ f := by
    have hFloor : (fourCoreFreePrimes2446.all fun q => decide (907039141 ≤ q)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hFloor f hf)
  have hdSmall : d ≤ fourCoreExteriorLimit2446 / 907039141 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (907039141 : ℕ))).2
      ((Nat.mul_le_mul_left d hfFloor).trans hBound)
  have hdCovered := List.all_eq_true.mp mixedBasesCovered d hd
  have hFactors : (fourCoreFreePrimes2446.all fun q =>
      if d * q ≤ fourCoreExteriorLimit2446 then fourCoreTerminalBaseTree2446.contains (d * q) else true) = true := by
    simpa only [fourCoreMixedBaseCovered, if_pos hdSmall] using hdCovered
  have hRow := List.all_eq_true.mp hFactors f hf
  exact CoreTree.mem_of_contains (by simpa only [if_pos hBound] using hRow)

#print axioms four_core_terminal_base_of_exterior2446
#print axioms four_core_terminal_base_of_mixed2446


end OMA.Erdos1052Z11FourCoreSuccessorData2446
