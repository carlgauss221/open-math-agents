import Erdos1052Z11PairCoreSuccessorData2446
import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PairCoreSuccessorData2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FourCoreSuccessorData2446 (fourCoreExteriorPrimes2446)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

/-- The extended exterior tree appends entries to the previous catalogue. -/
theorem pair_core_exterior_of_four_core2446 {p : ℕ} (hp : p ∈ fourCoreExteriorPrimes2446) :
    p ∈ pairCoreExteriorPrimes2446 :=
  List.mem_append_left _ hp

/-- All products of at most four free core primes within the cutoff are covered. -/
theorem pair_core_product_mem2446 {b : ℕ} (hb : b ∈ partners) {F : Finset ℕ}
    (hF : F ⊆ free b) (hCard : F.card ≤ 4) (hBound : (∏ p ∈ F, p) ≤ pairCoreExteriorLimit2446) :
    (∏ p ∈ F, p) ∈ pairCoreCoreProducts2446 := by
  have hChecked : ∀ b ∈ partners, ∀ k ∈ Finset.range 5, ∀ S ∈ (free b).powersetCard k,
      (∏ p ∈ S, p) ≤ pairCoreExteriorLimit2446 → pairCoreCoreProductTree2446.contains (∏ p ∈ S, p) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (hChecked b hb F.card (Finset.mem_range.mpr (by omega))
    F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hBound)

/-- Products of one or two free core primes give the multipliers of one exterior. -/
theorem pair_core_free_multiplier_mem2446 {b : ℕ} (hb : b ∈ partners) {F : Finset ℕ}
    (hF : F ⊆ free b) (hPos : 1 ≤ F.card) (hCard : F.card ≤ 2) :
    (∏ p ∈ F, p) ∈ pairCoreFreeMultipliers2446 := by
  have hChecked : ∀ b ∈ partners, ∀ k ∈ Finset.range 3, 1 ≤ k → ∀ S ∈ (free b).powersetCard k,
      (∏ p ∈ S, p) ∈ pairCoreFreeMultipliers2446 := by decide +kernel
  exact hChecked b hb F.card (Finset.mem_range.mpr (by omega)) hPos F
    (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩)

theorem pair_core_terminal_base_of_core2446 {A : ℕ} (hA : A ∈ pairCoreCoreProducts2446) :
    A ∈ pairCoreTerminalBases2446 := by
  simp only [pairCoreTerminalBases2446, List.mem_append]
  tauto

theorem pair_core_terminal_base_of_exterior2446 {A : ℕ} (hA : A ∈ pairCoreExteriorPrimes2446) :
    A ∈ pairCoreTerminalBases2446 := by
  simp only [pairCoreTerminalBases2446, List.mem_append]
  tauto

theorem pair_core_free_multiplier_floor2446 {f : ℕ} (hf : f ∈ pairCoreFreeMultipliers2446) :
    907039141 ≤ f := by
  have hChecked : (pairCoreFreeMultipliers2446.all fun p => decide (907039141 ≤ p)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hChecked f hf)

#print axioms pair_core_product_mem2446
#print axioms pair_core_free_multiplier_mem2446
#print axioms pair_core_exterior_of_four_core2446

end OMA.Erdos1052Z11PairCoreSuccessorData2446
