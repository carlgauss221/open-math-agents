import Erdos1052Z11NearGroupedSixthMultiplierData
import Mathlib.Data.Finset.Powerset

namespace OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearGroupedSixthMultiplierData (nearGroupedSixthCoreMultiplierList)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

private theorem first_nearer_count :
    (nearGroupedSixthCoreMultiplierList 57541523965341613 25364273089539473407).toFinset.card = 86 := by
  decide +kernel

private theorem first_farther_count :
    (nearGroupedSixthCoreMultiplierList 57541523965341613 40509232342592651263).toFinset.card = 86 := by
  decide +kernel

private theorem second_nearer_count :
    (nearGroupedSixthCoreMultiplierList 57541523968855453 25364273089539473407).toFinset.card = 92 := by
  decide +kernel

private theorem second_farther_count :
    (nearGroupedSixthCoreMultiplierList 57541523968855453 40509232342592651263).toFinset.card = 93 := by
  decide +kernel

theorem near_grouped_sixth_core_multiplier_counts :
    (nearGroupedSixthCoreMultiplierList 57541523965341613 25364273089539473407).toFinset.card = 86 ∧
    (nearGroupedSixthCoreMultiplierList 57541523965341613 40509232342592651263).toFinset.card = 86 ∧
    (nearGroupedSixthCoreMultiplierList 57541523968855453 25364273089539473407).toFinset.card = 92 ∧
    (nearGroupedSixthCoreMultiplierList 57541523968855453 40509232342592651263).toFinset.card = 93 :=
  ⟨first_nearer_count, first_farther_count, second_nearer_count, second_farther_count⟩

private def CoreProductsChecked (b c : ℕ) : Prop :=
    ∀ k ∈ Finset.range 4, ∀ F ∈ (availableFactors b c).powersetCard k,
      2 * (∏ d ∈ F, d) ≤ 10 ^ 29 → (∏ d ∈ F, d) ∈ nearGroupedSixthCoreMultiplierList b c

private theorem first_nearer_products : CoreProductsChecked 57541523965341613 25364273089539473407 := by
  unfold CoreProductsChecked
  decide +kernel

private theorem first_farther_products : CoreProductsChecked 57541523965341613 40509232342592651263 := by
  unfold CoreProductsChecked
  decide +kernel

private theorem second_nearer_products : CoreProductsChecked 57541523968855453 25364273089539473407 := by
  unfold CoreProductsChecked
  decide +kernel

private theorem second_farther_products : CoreProductsChecked 57541523968855453 40509232342592651263 := by
  unfold CoreProductsChecked
  decide +kernel

private theorem core_products_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    CoreProductsChecked b c := by
  have hbCases : ∀ d ∈ partners, d = 57541523965341613 ∨ d = 57541523968855453 := by
    decide +kernel
  have hcCases : ∀ d ∈ closePrimes, d = 25364273089539473407 ∨ d = 40509232342592651263 := by
    decide +kernel
  rcases hbCases b hb with rfl | rfl <;> rcases hcCases c hc with rfl | rfl
  · exact first_nearer_products
  · exact first_farther_products
  · exact second_nearer_products
  · exact second_farther_products

/-- Every product of up to three available core factors within the sixth cutoff occurs
in the multiplier list for its profile. -/
theorem near_grouped_sixth_core_multiplier_mem {b c : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hCard : F.card ≤ 3) (hBound : 2 * (∏ d ∈ F, d) ≤ 10 ^ 29) :
    (∏ d ∈ F, d) ∈ nearGroupedSixthCoreMultiplierList b c := by
  exact core_products_checked hb hc F.card (Finset.mem_range.mpr (Nat.lt_succ_of_le hCard))
    F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hBound

#print axioms near_grouped_sixth_core_multiplier_counts
#print axioms near_grouped_sixth_core_multiplier_mem

end OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers
