import Erdos1052Z11FarLateCoreOrderFirst

namespace OMA.Erdos1052Z11FarLateCoreOrderArithmetic

open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)

set_option maxRecDepth 18000
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000

theorem second_pure_core_check :
    pureCoreListCheck (farLateCoreMultiplierList 57541523968855453) = true := by
  decide +kernel

private def extraMultipliers : List ℕ :=
  (farLateCoreMultiplierList 57541523968855453).filter fun M =>
    !(farLateCoreMultiplierList 57541523965341613).contains M

private theorem extra_core_eighth_check : coreEighthListCheck extraMultipliers = true := by
  decide +kernel

theorem second_core_eighth_check :
    coreEighthListCheck (farLateCoreMultiplierList 57541523968855453) = true := by
  refine List.all_eq_true.mpr fun M hM => ?_
  by_cases hFirst : M ∈ farLateCoreMultiplierList 57541523965341613
  · exact List.all_eq_true.mp first_core_eighth_check M hFirst
  · have hExtra : M ∈ extraMultipliers :=
      List.mem_filter.mpr ⟨hM, by simp [List.contains_eq_mem, hFirst]⟩
    exact List.all_eq_true.mp extra_core_eighth_check M hExtra

end OMA.Erdos1052Z11FarLateCoreOrderArithmetic
