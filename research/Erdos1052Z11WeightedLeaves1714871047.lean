import Erdos1052Z11WeightedLeavesAfter119002003LayerTwo
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedLeaves1714871047

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open private ratio split_product from Erdos1052Z11FineLeaves
open private ratio_one from Erdos1052Z11FineLeavesLayerSeven
open private retained from Erdos1052Z11WeightedLeavesAfter119002003
open private extendedExceptions geometricTail geometric_bound from Erdos1052Z11WeightedLeavesAfter119002003LayerTwo

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Give 1714871047 an individual weight, retaining all previously weighted leaves. -/
def weighted : Finset ℕ := insert 1714871047 OMA.Erdos1052Z11WeightedLeavesAfter119002003LayerTwo.weighted

private def remaining : Finset ℕ := retained.erase 1714871047

/-- The existing geometric tail after removing the individually weighted leaf 1714871047. -/
def tailBound : ℚ := (∏ p ∈ remaining, ratio p) * geometricTail

private theorem unweighted_bound {R : Finset ℕ}
    (hp : ∀ x ∈ R, x.Prime) (hne : ∀ x ∈ R, x ∉ weighted)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ tailBound := by
  let S := R.filter (fun p => p ∉ remaining)
  have hCover : ∀ p ∈ extendedExceptions, p ∈ weighted ∨ p ∈ remaining := by decide +kernel
  have hβ (p : ℕ) (hpR : p ∈ R) : 1 ≤ ratio p ∧ ratio p ≤ ratio p :=
    ⟨ratio_one (hp p hpR).two_le, le_rfl⟩
  have hTwo : ∀ p ∈ remaining, 2 ≤ p := by decide
  have hRetained (p : ℕ) (hpR : p ∈ remaining) : 1 ≤ ratio p :=
    ratio_one (hTwo p hpR)
  have ht := geometric_bound (R := S)
    (fun p hpS => hp p (Finset.mem_filter.mp hpS).1)
    (fun p hpS hx => by
      obtain ⟨hpR, hpNo⟩ := Finset.mem_filter.mp hpS
      exact (hCover p hx).elim (hne p hpR) hpNo)
    (fun p hpS => hform p (Finset.mem_filter.mp hpS).1)
  have hn : 0 ≤ ∏ p ∈ remaining, ratio p :=
    Finset.prod_nonneg fun p hpR => zero_le_one.trans (hRetained p hpR)
  exact (split_product ratio hβ hRetained).trans (mul_le_mul_of_nonneg_left ht hn)

/-- Bound the 11-adic leaves after weighting 1714871047 individually. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hOne : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p) :
    ∏ p ∈ L, β p ≤ (∏ p ∈ weighted, β p) * tailBound := by
  let R := L.filter (fun p => p ∉ weighted)
  have hTwo : ∀ p ∈ weighted, 2 ≤ p := by decide
  have hD (p : ℕ) (hp : p ∈ weighted) : 1 ≤ β p := hOne p (hTwo p hp)
  have htail := unweighted_bound (R := R)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      obtain ⟨hz, hf⟩ := hform p hmem
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 11)
        (Nat.succ_ne_zero p) hf
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp p hmem).1.eq_two_or_odd.resolve_left (hLp p hmem).2
        have hzo : (11 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 11 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

end OMA.Erdos1052Z11WeightedLeaves1714871047
