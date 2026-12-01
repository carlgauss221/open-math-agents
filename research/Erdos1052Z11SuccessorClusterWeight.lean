import Erdos1052Z11SupplierProductValuation

namespace OMA.Erdos1052Z11SuccessorClusterWeight

open scoped BigOperators
open OMA.Erdos1052Z11SupplierProductValuation

/-- The total binary successor valuation of primes supplied within the cluster or by `z`. -/
theorem successor_cluster_weight_le {C : Finset ℕ} {z L : ℕ}
    (hPrime : ∀ p ∈ C, p.Prime) (hOdd : ∀ p ∈ C, Odd p)
    (hzFresh : z ∉ C) (hNext : ∀ p ∈ C, ∃ q ∈ insert z C, p ∣ q + 1)
    (hzCap : z + 1 ≤ 2 ^ L) :
    (∑ p ∈ C, padicValNat 2 (p + 1)) ≤ L + C.card := by
  have hOddPrime (p : ℕ) (hp : p ∈ C) : p.Prime ∧ p ≠ 2 :=
    ⟨hPrime p hp, fun h => (by decide : ¬ Odd (2 : ℕ)) (h ▸ hOdd p hp)⟩
  obtain ⟨S, hS, _, hWeight⟩ := supplier_product_bound hOddPrime hNext
  have hOutside : insert z C \ C = {z} := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1.resolve_right h.2
    · rintro rfl
      exact ⟨Or.inl rfl, hzFresh⟩
  rw [hOutside] at hS
  have hSuppliers : (∏ q ∈ S, (q + 1)) ≤ z + 1 := by
    have hDvd : (∏ q ∈ S, (q + 1)) ∣ ∏ q ∈ ({z} : Finset ℕ), (q + 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hS
    rw [Finset.prod_singleton] at hDvd
    exact Nat.le_of_dvd (Nat.succ_pos z) hDvd
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    _ ≤ 2 ^ C.card * ∏ q ∈ S, (q + 1) := hWeight
    _ ≤ 2 ^ C.card * 2 ^ L := Nat.mul_le_mul_left _ (hSuppliers.trans hzCap)
    _ = 2 ^ (L + C.card) := by rw [Nat.add_comm L, pow_add]

end OMA.Erdos1052Z11SuccessorClusterWeight
