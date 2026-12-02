import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11BinaryBlockBoundedByPrefix

open scoped BigOperators
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- When at most one large seed prime lies outside a prefix, one block uses
only prefix primes and fewer large primes than the whole seed. -/
theorem binary_block_bounded_by_prefix {T S G U : Finset ℕ} {A B M L k : ℕ}
    (hPartition : S ∪ G = T) (hDisjoint : Disjoint S G) (hPrime : ∀ p ∈ T, p.Prime)
    (hSeed : A * B ∣ ∏ p ∈ T, p) (hA : M < A) (hB : M < B)
    (hCount : (G.filter (fun p => p ∣ A * B)).card ≤ k + 1)
    (hOut : ((G.filter (fun p => p ∣ A * B)) \ U).card ≤ 1)
    (hSmall : ∀ c, c ∣ A * B → (∏ p ∈ S.filter (fun p => p ∣ c), p) ≤ M)
    (hPrefix : ∀ V ⊆ U, V.card ≤ k → (∏ p ∈ V, p) ≤ L) :
    A ≤ M * L ∨ B ≤ M * L := by
  let F (c : ℕ) := G.filter (fun p => p ∣ c)
  have hSub (c : ℕ) (hc : c ∣ A * B) : F c ⊆ F (A * B) := by
    intro p hp
    obtain ⟨hpG, hpC⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpG, hpC.trans hc⟩
  have hProduct (c : ℕ) (hc : c ∣ A * B) :
      c = (∏ p ∈ S.filter (fun p => p ∣ c), p) * ∏ p ∈ F c, p := by
    have hProd := prime_divisor_filter_product_eq hPrime (hc.trans hSeed)
    rw [← hPartition, Finset.filter_union,
      Finset.prod_union (hDisjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at hProd
    exact hProd.symm
  have hNonempty (c : ℕ) (hc : c ∣ A * B) (hcM : M < c) : (F c).Nonempty := by
    by_contra! hEmpty
    have hProd := hProduct c hc
    rw [hEmpty, Finset.prod_empty, mul_one] at hProd
    exact hcM.not_ge (hProd.le.trans (hSmall c hc))
  have hADvd : A ∣ A * B := dvd_mul_right A B
  have hBDvd : B ∣ A * B := dvd_mul_left B A
  have hCoprime := coprime_of_mul_dvd_prime_product hPrime hSeed
  have hApart : Disjoint (F A) (F B) := Finset.disjoint_left.mpr fun p hpA hpB =>
    ((hPrime p (hPartition ▸ Finset.mem_union_right S (Finset.mem_filter.mp hpA).1)).coprime_iff_not_dvd.mp
      (hCoprime.coprime_dvd_left (Finset.mem_filter.mp hpA).2)) (Finset.mem_filter.mp hpB).2
  have hSum := (Finset.card_le_card
    (Finset.union_subset (hSub A hADvd) (hSub B hBDvd))).trans hCount
  rw [Finset.card_union_of_disjoint hApart] at hSum
  have hkA : (F A).card ≤ k := by
    have hBPos := Finset.card_pos.mpr (hNonempty B hBDvd hB)
    omega
  have hkB : (F B).card ≤ k := by
    have hAPos := Finset.card_pos.mpr (hNonempty A hADvd hA)
    omega
  have hBound (c : ℕ) (hc : c ∣ A * B) (hk : (F c).card ≤ k) (hU : F c ⊆ U) : c ≤ M * L :=
    (hProduct c hc).le.trans (Nat.mul_le_mul (hSmall c hc) (hPrefix (F c) hU hk))
  by_cases hUA : F A ⊆ U
  · exact Or.inl (hBound A hADvd hkA hUA)
  · refine Or.inr (hBound B hBDvd hkB ?_)
    obtain ⟨p, hpA, hpU⟩ := Finset.not_subset.mp hUA
    intro q hqB
    by_contra hqU
    have hp := Finset.mem_sdiff.mpr ⟨hSub A hADvd hpA, hpU⟩
    have hq := Finset.mem_sdiff.mpr ⟨hSub B hBDvd hqB, hqU⟩
    have hNe : p ≠ q := fun hEq => (Finset.disjoint_left.mp hApart hpA) (hEq.symm ▸ hqB)
    have hPair := (Finset.card_le_card (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))).trans hOut
    rw [Finset.card_pair hNe] at hPair
    omega

#print axioms binary_block_bounded_by_prefix

end OMA.Erdos1052Z11BinaryBlockBoundedByPrefix
