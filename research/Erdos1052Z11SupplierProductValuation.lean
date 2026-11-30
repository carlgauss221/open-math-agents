import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11SupplierProductValuation

open scoped BigOperators

/-- The bound with the selected supplier for each prime and the external image of that map. -/
theorem supplier_product_bound_with_map {N P : Finset ℕ}
    (hPrime : ∀ r ∈ N, r.Prime ∧ r ≠ 2)
    (hSupply : ∀ r ∈ N, ∃ q ∈ P, r ∣ q + 1) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ), S = N.image f \ N ∧
      (∀ r ∈ N, f r ∈ P ∧ r ∣ f r + 1) ∧ S ⊆ P \ N ∧ S.card ≤ N.card ∧
      2 ^ (∑ r ∈ N, padicValNat 2 (r + 1)) ≤ 2 ^ N.card * ∏ q ∈ S, (q + 1) := by
  classical
  let f (r : ℕ) : ℕ := if hr : r ∈ N then Classical.choose (hSupply r hr) else 0
  have hf (r : ℕ) (hr : r ∈ N) : f r ∈ P ∧ r ∣ f r + 1 := by
    simpa only [f, dif_pos hr] using Classical.choose_spec (hSupply r hr)
  let S := N.image f \ N
  have hSub : S ⊆ P \ N := by
    intro q hq
    obtain ⟨hqI, hqN⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqI
    exact Finset.mem_sdiff.mpr ⟨(hf r hr).1, hqN⟩
  have hCard : S.card ≤ N.card :=
    (Finset.card_le_card (Finset.sdiff_subset : S ⊆ N.image f)).trans Finset.card_image_le
  have hDisjoint : Disjoint N S := Finset.disjoint_left.mpr fun q hq hqS =>
    (Finset.mem_sdiff.mp hqS).2 hq
  have hSupplier (r : ℕ) (hr : r ∈ N) : f r ∈ N ∪ S := by
    by_cases hIn : f r ∈ N
    · exact Finset.mem_union_left S hIn
    · exact Finset.mem_union_right N (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f hr, hIn⟩)
  let M := ∏ r ∈ N, r
  let K := ∑ r ∈ N, padicValNat 2 (r + 1)
  let A := ∏ q ∈ N ∪ S, (q + 1)
  have hSplit : A = (∏ r ∈ N, (r + 1)) * ∏ q ∈ S, (q + 1) := Finset.prod_union hDisjoint
  have hMDvd : M ∣ A := Finset.prod_primes_dvd A (fun r hr => (hPrime r hr).1.prime)
    fun r hr => (hf r hr).2.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) (hSupplier r hr))
  have hPow : (2 : ℕ) ^ K ∣ ∏ r ∈ N, (r + 1) := by
    dsimp only [K]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hTwo : (2 : ℕ) ^ K ∣ A := by
    rw [hSplit]
    exact hPow.trans (dvd_mul_right _ _)
  have hCoprime : Nat.Coprime 2 M := Nat.Coprime.prod_right fun r hr =>
    (Nat.coprime_primes Nat.prime_two (hPrime r hr).1).mpr (hPrime r hr).2.symm
  have hProdDvd := (Nat.Coprime.pow_left K hCoprime).mul_dvd_of_dvd_of_dvd hTwo hMDvd
  have hAPos : 0 < A := Finset.prod_pos fun q _ => Nat.succ_pos q
  have hMPos : 0 < M := Finset.prod_pos fun r hr => (hPrime r hr).1.pos
  have hWeight : (∏ r ∈ N, (r + 1)) ≤ (2 : ℕ) ^ N.card * M := calc
    _ ≤ ∏ r ∈ N, 2 * r := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r hr => by
      have hrPos := (hPrime r hr).1.pos
      omega
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨f, S, rfl, hf, hSub, hCard, Nat.le_of_mul_le_mul_right ?_ hMPos⟩
  calc
    (2 : ℕ) ^ K * M ≤ A := Nat.le_of_dvd hAPos hProdDvd
    _ = (∏ r ∈ N, (r + 1)) * ∏ q ∈ S, (q + 1) := hSplit
    _ ≤ ((2 : ℕ) ^ N.card * M) * ∏ q ∈ S, (q + 1) := Nat.mul_le_mul_right _ hWeight
    _ = ((2 : ℕ) ^ N.card * ∏ q ∈ S, (q + 1)) * M := by ac_rfl

/-- The successor weights of selected suppliers bound the binary valuations of the supplied primes. -/
theorem supplier_product_bound {N P : Finset ℕ}
    (hPrime : ∀ r ∈ N, r.Prime ∧ r ≠ 2)
    (hSupply : ∀ r ∈ N, ∃ q ∈ P, r ∣ q + 1) :
    ∃ S ⊆ P \ N, S.card ≤ N.card ∧
      2 ^ (∑ r ∈ N, padicValNat 2 (r + 1)) ≤ 2 ^ N.card * ∏ q ∈ S, (q + 1) := by
  obtain ⟨_, S, _, _, hSub, hCard, hBound⟩ := supplier_product_bound_with_map hPrime hSupply
  exact ⟨S, hSub, hCard, hBound⟩

/-- Full cardinality forces the suppliers to be distinct and all outside the supplied set. -/
theorem supplier_image_of_full_card {N F : Finset ℕ} {f : ℕ → ℕ}
    (hF : F = N.image f \ N) (hFull : F.card = N.card) :
    Set.InjOn f (N : Set ℕ) ∧ F = N.image f := by
  have hSub : F ⊆ N.image f := by rw [hF]; exact Finset.sdiff_subset
  have hImageCard : (N.image f).card = N.card :=
    le_antisymm Finset.card_image_le (hFull ▸ Finset.card_le_card hSub)
  exact ⟨Finset.card_image_iff.mp hImageCard,
    Finset.eq_of_subset_of_card_le hSub (hImageCard.trans hFull.symm).le⟩

end OMA.Erdos1052Z11SupplierProductValuation
