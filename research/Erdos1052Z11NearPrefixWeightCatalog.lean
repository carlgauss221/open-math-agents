import Erdos1052Z11NearEightCatalogData
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11NearPrefixWeightCatalog

open scoped BigOperators
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeList near_five_prime_tree_valid)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList near_eight_prime_tree_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1024

private theorem sum_weights_le_of_excess {F : Finset ℕ} {xs : List ℕ} {base extra : ℕ}
    (hSub : F ⊆ xs.toFinset) (hDistinct : xs.Nodup)
    (hExtra : (xs.map fun x => padicValNat 2 (x + 1) - base).sum ≤ extra) :
    (∑ x ∈ F, padicValNat 2 (x + 1)) ≤ F.card * base + extra := by
  have hExcess : (∑ x ∈ F, (padicValNat 2 (x + 1) - base)) ≤ extra := by
    calc
      _ ≤ ∑ x ∈ xs.toFinset, (padicValNat 2 (x + 1) - base) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
      _ = (xs.map fun x => padicValNat 2 (x + 1) - base).sum := List.sum_toFinset _ hDistinct
      _ ≤ extra := hExtra
  calc
    _ ≤ ∑ x ∈ F, (base + (padicValNat 2 (x + 1) - base)) :=
      Finset.sum_le_sum fun x _ => by omega
    _ = F.card * base + (∑ x ∈ F, (padicValNat 2 (x + 1) - base)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ _ := Nat.add_le_add_left hExcess _

/-- Bound the valuation of four distinct entries in the early catalog below the fourth cutoff. -/
theorem first_four_weights_le {F : Finset ℕ} (hCard : F.card = 4)
    (hSub : F ⊆ (nearFivePrimeList.filter (fun x => x < 94 * 10 ^ 24)).toFinset) :
    (∑ x ∈ F, padicValNat 2 (x + 1)) ≤ 218 := by
  have hDistinct : nearFivePrimeList.Nodup :=
    (CoreTree.valid_spec near_five_prime_tree_valid).2.1.imp ne_of_lt
  have hExtra : ((nearFivePrimeList.filter (fun x => x < 94 * 10 ^ 24)).map
      (fun x => padicValNat 2 (x + 1) - 44)).sum ≤ 42 := by
    decide +kernel
  have hBound := sum_weights_le_of_excess (base := 44) (extra := 42)
    hSub (List.Nodup.filter _ hDistinct) hExtra
  rw [hCard] at hBound
  exact hBound

/-- Bound the valuation of four distinct entries in the eighth-prime catalog. -/
theorem next_four_weights_le {F : Finset ℕ} (hCard : F.card = 4)
    (hSub : F ⊆ nearEightPrimeList.toFinset) : (∑ x ∈ F, padicValNat 2 (x + 1)) ≤ 337 := by
  have hDistinct : nearEightPrimeList.Nodup :=
    (CoreTree.valid_spec near_eight_prime_tree_valid).2.1.imp ne_of_lt
  have hExtra : (nearEightPrimeList.map (fun x => padicValNat 2 (x + 1) - 75)).sum ≤ 37 := by
    decide +kernel
  have hBound := sum_weights_le_of_excess (base := 75) (extra := 37) hSub hDistinct hExtra
  rw [hCard] at hBound
  exact hBound

#print axioms first_four_weights_le
#print axioms next_four_weights_le

end OMA.Erdos1052Z11NearPrefixWeightCatalog
