import Erdos1052Z11FourCoreSuccessorData2446
import Erdos1052Z11ExtendedSuccessorData2446
import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourCoreSuccessorData2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11ExtendedSuccessorData2446 (extendedExteriorPrimes2446)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 30000
set_option maxHeartbeats 90000000

/-- Extend previous catalogue coverage without repeating its row checks. -/
theorem four_core_exterior_of_extended2446 {p : ℕ} (hp : p ∈ extendedExteriorPrimes2446) :
    p ∈ fourCoreExteriorPrimes2446 := by
  have hChecked : (extendedExteriorPrimes2446.all fourCoreExteriorTree2446.contains) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hChecked p hp)

/-- Every bounded product of at most four free core primes has an entry. -/
theorem four_core_core_product_mem2446 {b : ℕ} (hb : b ∈ partners) {F : Finset ℕ}
    (hF : F ⊆ free b) (hCard : F.card ≤ 4) (hBound : (∏ p ∈ F, p) ≤ fourCoreExteriorLimit2446) :
    (∏ p ∈ F, p) ∈ fourCoreCoreProducts2446 := by
  have hChecked : ∀ b ∈ partners, ∀ k ∈ Finset.range 5, ∀ K ∈ (free b).powersetCard k,
      (∏ p ∈ K, p) ≤ fourCoreExteriorLimit2446 → fourCoreCoreProductTree2446.contains (∏ p ∈ K, p) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (hChecked b hb F.card (Finset.mem_range.mpr (by omega))
    F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hBound)

theorem four_core_free_mem2446 {b : ℕ} (hb : b ∈ partners) {f : ℕ} (hf : f ∈ free b) :
    f ∈ fourCoreFreePrimes2446 :=
  (by decide +kernel : ∀ b ∈ partners, ∀ f ∈ free b, f ∈ fourCoreFreePrimes2446) b hb f hf

theorem four_core_terminal_base_of_core2446 {A : ℕ} (hA : A ∈ fourCoreCoreProducts2446) :
    A ∈ fourCoreTerminalBases2446 := by
  have hChecked : (fourCoreCoreProducts2446.all fourCoreTerminalBaseTree2446.contains) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hChecked A hA)

#print axioms four_core_exterior_of_extended2446
#print axioms four_core_core_product_mem2446
#print axioms four_core_free_mem2446
#print axioms four_core_terminal_base_of_core2446

end OMA.Erdos1052Z11FourCoreSuccessorData2446
