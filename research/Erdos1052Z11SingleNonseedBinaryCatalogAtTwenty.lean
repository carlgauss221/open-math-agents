import Erdos1052Z11Core45BinaryAtTwenty

namespace OMA.Erdos1052Z11SingleNonseedBinaryCatalogAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def singleNonseedFarBinaryHalves : List ℕ :=
  nearEighteenBinaryHalfIndices.filter fun s => decide (2657 ≤ s ∧ s < 16411)

def singleNonseedBinaryHalves : List ℕ :=
  nearEighteenBinaryHalfIndices.filter fun s => decide (2657 ≤ s ∧ s < 17953)

theorem single_nonseed_far_binary_halves_count : singleNonseedFarBinaryHalves.length = 154 := by
  decide +kernel

theorem single_nonseed_binary_halves_count : singleNonseedBinaryHalves.length = 182 := by
  decide +kernel

theorem single_nonseed_binary_half_catalog_bounds {s : ℕ} :
    (s ∈ singleNonseedBinaryHalves → s ≤ 17921) ∧
    (s ∈ singleNonseedFarBinaryHalves → s ≤ 16369) := by
  have hAll : singleNonseedBinaryHalves.all (fun i => decide (i ≤ 17921)) = true := by
    decide +kernel
  have hFar : singleNonseedFarBinaryHalves.all (fun i => decide (i ≤ 16369)) = true := by
    decide +kernel
  exact ⟨fun hs => of_decide_eq_true (List.all_eq_true.mp hAll s hs),
    fun hs => of_decide_eq_true (List.all_eq_true.mp hFar s hs)⟩

/-- The one-nonseed binary cutoffs place the half-index in the corresponding
finite windows of the verified catalog. -/
theorem core45_single_nonseed_binary_half_catalog_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    (padicValNat 2 n < 35906 → padicValNat 2 n / 2 ∈ singleNonseedBinaryHalves) ∧
    (padicValNat 2 n < 32822 → padicValNat 2 n / 2 ∈ singleNonseedFarBinaryHalves) := by
  have hsLo := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hs (hm : padicValNat 2 n < 35906) : padicValNat 2 n / 2 ∈ nearEighteenBinaryHalfIndices :=
    (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (by omega)).1
  constructor
  · intro hm
    unfold singleNonseedBinaryHalves
    exact List.mem_filter.mpr ⟨hs hm, decide_eq_true ⟨hsLo, by omega⟩⟩
  · intro hm
    unfold singleNonseedFarBinaryHalves
    exact List.mem_filter.mpr ⟨hs (by omega), decide_eq_true ⟨hsLo, by omega⟩⟩

#print axioms single_nonseed_far_binary_halves_count
#print axioms single_nonseed_binary_halves_count
#print axioms single_nonseed_binary_half_catalog_bounds
#print axioms core45_single_nonseed_binary_half_catalog_at_twenty

end OMA.Erdos1052Z11SingleNonseedBinaryCatalogAtTwenty
