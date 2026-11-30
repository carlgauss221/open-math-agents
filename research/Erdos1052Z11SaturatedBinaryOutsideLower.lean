import Erdos1052Z11SaturatedBlockOutsideFactors
import Mathlib.Data.List.Prime

namespace OMA.Erdos1052Z11SaturatedBinaryOutsideLower

open scoped BigOperators
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_block_outside_factor)

/-- The prime belonging to a binary block leaves a cofactor supported on
prefix primes dividing the binary product. -/
theorem saturated_binary_block_outside_factor {S U : Finset ℕ} {A B : List ℕ} {a : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hCount : (S \ U).card = (A ++ B).length)
    (hDvd : (A ++ B).prod ∣ ∏ p ∈ S, p)
    (hLarge : ∀ d ∈ A ++ B, (∏ p ∈ U, p) < d) (ha : a ∈ A) :
    ∃ p ∈ S \ U, p ∣ a ∧ a ∣ p * (∏ r ∈ U.filter (· ∣ A.prod), r) ∧
      ∀ q ∈ S \ U, q ∣ a → q = p := by
  obtain ⟨p, hp, hpa, haFull, hUnique⟩ :=
    saturated_block_outside_factor hU hS hCount hDvd hLarge (List.mem_append_left B ha)
  let V := U.filter (· ∣ A.prod)
  have hV : V ⊆ U := Finset.filter_subset _ _
  have haCoprime : a.Coprime (∏ r ∈ U \ V, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hrU, hrV⟩ := Finset.mem_sdiff.mp hr
    have hrPrime := hS r (hU hrU)
    have hrNotDvd : ¬ r ∣ a := fun h =>
      hrV (Finset.mem_filter.mpr ⟨hrU, h.trans (List.dvd_prod ha)⟩)
    exact (hrPrime.coprime_iff_not_dvd.mpr hrNotDvd).symm
  have haFiltered : a ∣ p * (∏ r ∈ V, r) := by
    apply haCoprime.dvd_of_dvd_mul_right
    calc
      a ∣ p * (∏ r ∈ U, r) := haFull
      _ = p * ((∏ r ∈ U \ V, r) * (∏ r ∈ V, r)) := by rw [Finset.prod_sdiff hV]
      _ = (p * (∏ r ∈ V, r)) * (∏ r ∈ U \ V, r) := by ac_rfl
  exact ⟨p, hp, hpa, haFiltered, hUnique⟩

/-- In a saturated partition, the prefix primes dividing the binary product
control the lower bound on each exterior divisor of that product. -/
theorem saturated_binary_outside_lower {S U : Finset ℕ} {A B : List ℕ} {L M : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hCount : (S \ U).card = (A ++ B).length)
    (hDvd : (A ++ B).prod ∣ ∏ p ∈ S, p)
    (hLarge : ∀ d ∈ A ++ B, (∏ p ∈ U, p) < d)
    (hBinaryPrefix : (∏ p ∈ U.filter (· ∣ A.prod), p) ≤ M)
    (hALarge : ∀ a ∈ A, L * M < a) :
    ∀ p ∈ S \ U, p ∣ A.prod → L < p := by
  intro p hp hpBinary
  have hpPrime := hS p (Finset.mem_sdiff.mp hp).1
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpPrime)).mp hpBinary
  obtain ⟨q, _, _, haBound, hUnique⟩ := saturated_binary_block_outside_factor hU hS hCount hDvd hLarge ha
  have haFiltered : a ∣ p * (∏ r ∈ U.filter (· ∣ A.prod), r) := (hUnique p hp hpa).symm ▸ haBound
  let V := U.filter (· ∣ A.prod)
  have hVPos : 0 < ∏ r ∈ V, r := Finset.prod_pos fun r hr => (hS r (hU ((Finset.filter_subset _ _) hr))).pos
  have haLe := Nat.le_of_dvd (Nat.mul_pos hpPrime.pos hVPos) haFiltered
  exact Nat.lt_of_mul_lt_mul_right
    ((hALarge a ha).trans_le (haLe.trans (Nat.mul_le_mul_left p hBinaryPrefix)))

#print axioms saturated_binary_outside_lower

end OMA.Erdos1052Z11SaturatedBinaryOutsideLower
