import Erdos1052Z11ExtendedSuccessorData2446
import Erdos1052Z11UniversalSuccessorData2446
import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExtendedSuccessorData2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11UniversalSuccessorData2446 (universalExteriorPrimes2446)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 30000
set_option maxHeartbeats 90000000

/-- Extend previous catalogue coverage without repeating its row checks. -/
theorem extended_exterior_of_universal2446 {p : ℕ} (hp : p ∈ universalExteriorPrimes2446) :
    p ∈ extendedExteriorPrimes2446 := by
  have hChecked : (universalExteriorPrimes2446.all extendedExteriorTree2446.contains) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hChecked p hp)

/-- Every bounded product of at most three free core primes has an entry. -/
theorem extended_core_product_mem2446 {b : ℕ} (hb : b ∈ partners) {F : Finset ℕ}
    (hF : F ⊆ free b) (hCard : F.card ≤ 3) (hBound : (∏ p ∈ F, p) ≤ extendedExteriorLimit2446) :
    (∏ p ∈ F, p) ∈ extendedCoreProducts2446 := by
  have hChecked : ∀ b ∈ partners, ∀ k ∈ Finset.range 4, ∀ K ∈ (free b).powersetCard k,
      (∏ p ∈ K, p) ≤ extendedExteriorLimit2446 → extendedCoreProductTree2446.contains (∏ p ∈ K, p) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (hChecked b hb F.card (Finset.mem_range.mpr (by omega))
    F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hBound)

theorem extended_free_mem2446 {b : ℕ} (hb : b ∈ partners) {f : ℕ} (hf : f ∈ free b) :
    f ∈ extendedFreePrimes2446 :=
  (by decide +kernel : ∀ b ∈ partners, ∀ f ∈ free b, f ∈ extendedFreePrimes2446) b hb f hf

theorem extended_terminal_base_of_core2446 {A : ℕ} (hA : A ∈ extendedCoreProducts2446) :
    A ∈ extendedTerminalBases2446 := by
  have hChecked : (extendedCoreProducts2446.all extendedTerminalBaseTree2446.contains) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hChecked A hA)

theorem extended_terminal_base_of_exterior2446 {A : ℕ} (hA : A ∈ extendedExteriorPrimes2446) :
    A ∈ extendedTerminalBases2446 := by
  have hChecked : (extendedExteriorPrimes2446.all extendedTerminalBaseTree2446.contains) = true := by
    decide +kernel
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hChecked A hA)

theorem extended_terminal_base_of_mixed2446 {d f : ℕ} (hd : d ∈ extendedExteriorPrimes2446)
    (hf : f ∈ extendedFreePrimes2446) (hBound : d * f ≤ extendedExteriorLimit2446) :
    d * f ∈ extendedTerminalBases2446 := by
  have hfFloor : 907039141 ≤ f := by
    have hFloor : (extendedFreePrimes2446.all fun q => decide (907039141 ≤ q)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hFloor f hf)
  let xs := extendedExteriorPrimes2446.filter (fun p => p ≤ extendedExteriorLimit2446 / 907039141)
  have hdXs : d ∈ xs := by
    refine List.mem_filter.mpr ⟨hd, decide_eq_true ?_⟩
    exact (Nat.le_div_iff_mul_le (by decide : 0 < (907039141 : ℕ))).2
      ((Nat.mul_le_mul_left d hfFloor).trans hBound)
  have hChecked : (xs.all fun p => extendedFreePrimes2446.all fun q =>
      if p * q ≤ extendedExteriorLimit2446 then extendedTerminalBaseTree2446.contains (p * q) else true) = true := by
    decide +kernel
  have hRow := List.all_eq_true.mp (List.all_eq_true.mp hChecked d hdXs) f hf
  exact CoreTree.mem_of_contains (by simpa only [if_pos hBound] using hRow)

#print axioms extended_exterior_of_universal2446
#print axioms extended_core_product_mem2446
#print axioms extended_free_mem2446
#print axioms extended_terminal_base_of_core2446
#print axioms extended_terminal_base_of_exterior2446
#print axioms extended_terminal_base_of_mixed2446

end OMA.Erdos1052Z11ExtendedSuccessorData2446
