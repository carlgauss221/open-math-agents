import Erdos1052Z11NonseedWeightOneBinarySupplier
import Erdos1052Z11ThreeNonseedWeightsWithBinarySuppliers
import Erdos1052Z11NineBinaryTwoNonseedChainBound

namespace OMA.Erdos1052Z11ThreeNonseedRootWeight

open scoped BigOperators
open OMA.Erdos1052Z11NonseedWeightOneBinarySupplier (nonseed_weight_le_of_one_binary_supplier)
open OMA.Erdos1052Z11ThreeNonseedWeightsWithBinarySuppliers
  (three_nonseed_weight_le_of_many_binary_suppliers)
open OMA.Erdos1052Z11NineBinaryTwoNonseedChainBound (binary_two_nonseed_chain_bound)

set_option Elab.async false

/-- Three nonseeds have a joint binary weight bound when their external
suppliers have the same successor and direct weight bounds as binary roots. -/
theorem three_nonseed_root_weight_le {m : ℕ} {N R : Finset ℕ} {source : ℕ → ℕ}
    (hN : N.card = 3)
    (hPrime : ∀ p ∈ N, p.Prime ∧ p ≠ 2)
    (hSource : ∀ p ∈ N, p < source p ∧ source p ∈ N ∪ R ∧ p ∣ source p + 1)
    (hOddRoot : ∀ p ∈ R, Odd p)
    (hRoot : ∀ p ∈ R, p + 1 ≤ (2 : ℕ) ^ (m / 2 + 1))
    (hLight : ∀ p ∈ N, source p ∈ R → padicValNat 2 (p + 1) ≤ m / 4 + 5) :
    (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ 3 * (m / 4 + 5) := by
  classical
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let receivers := (N.image source \ N) ∩ R
  by_cases hOne : receivers.card ≤ 1
  · have hSum := nonseed_weight_le_of_one_binary_supplier (E := ∅)
      (r := m / 2 + 1) (ell := 0) (Y := 1) hPrime
      (fun p hp => ⟨Finset.mem_union_left _ (hSource p hp).2.1, (hSource p hp).2.2⟩)
      (by simp) hOne hRoot (by simp) (by simp) (by decide)
    rw [hN] at hSum
    exact hSum.trans (by omega)
  let direct := N.filter fun p => source p ∈ R
  have hImage : receivers ⊆ direct.image source := by
    intro q hq
    obtain ⟨hqImage, hqRoot⟩ := Finset.mem_inter.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hqImage).1
    exact Finset.mem_image_of_mem source (Finset.mem_filter.mpr ⟨hp, hqRoot⟩)
  have hDirect : 2 ≤ direct.card :=
    (show 2 ≤ receivers.card by omega).trans ((Finset.card_le_card hImage).trans Finset.card_image_le)
  have hNonseed {p : ℕ} (hp : p ∈ N) : Odd p ∧ 3 ≤ p := by
    obtain ⟨hpPrime, hpNeTwo⟩ := hPrime p hp
    exact ⟨hpPrime.odd_of_ne_two hpNeTwo, lt_of_le_of_ne hpPrime.two_le hpNeTwo.symm⟩
  have hPair (p : ℕ) (hp : p ∈ N) (q : ℕ) (hq : q ∈ N)
      (hpq : source p = q) (hqRoot : source q ∈ R) : w p + w q ≤ m / 2 := by
    have hpDvd : p ∣ q + 1 := hpq ▸ (hSource p hp).2.2
    exact binary_two_nonseed_chain_bound (hOddRoot _ hqRoot) (hNonseed hq).1
      (hNonseed hp).1 (hNonseed hq).2 (hNonseed hp).2
      (hSource q hq).2.2 hpDvd (hRoot _ hqRoot)
  have hSum := three_nonseed_weight_le_of_many_binary_suppliers (E := ∅) (ell := 0)
    source w hN
    (fun p hp => ⟨(hSource p hp).1, Finset.mem_union_left _ (hSource p hp).2.1⟩)
    hDirect hLight (by simp) hPair
  exact hSum.trans (max_le le_rfl (max_le (by omega) (by omega)))

#print axioms three_nonseed_root_weight_le

end OMA.Erdos1052Z11ThreeNonseedRootWeight
