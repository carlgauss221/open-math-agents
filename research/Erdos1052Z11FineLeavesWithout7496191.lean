import Erdos1052Z11FineLeavesExtended
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FineLeavesWithout7496191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open private ratio exceptionalLeaves split_product from Erdos1052Z11FineLeaves
open private fineTail rowExceptions additionalLeaf leaf_tail from Erdos1052Z11FineLeavesExtended

/-- The seven layer bounds without the contribution of 7496191. -/
def tailBound : ℚ := fineTail

/-- Bound the 11-adic leaves with 7496191 absent. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hno : 7496191 ∉ L) (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h43 : 1 ≤ β 43) (h241 : 1 ≤ β 241) (h967 : 1 ≤ β 967)
    (h5323 : 1 ≤ β 5323) (h117127 : 1 ≤ β 117127) (h10307263 : 1 ≤ β 10307263) :
    ∏ p ∈ L, β p ≤
      (β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * tailBound := by
  classical
  let R := L.filter (fun p => p ∉ exceptionalLeaves)
  have hD : ∀ p ∈ exceptionalLeaves, 1 ≤ β p := by
    intro p hp
    simp only [exceptionalLeaves, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h43
    · exact h241
    · exact h967
    · exact h5323
    · exact h117127
    · exact h10307263
  have htail := leaf_tail (R := R)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => by
      have hR := Finset.mem_filter.mp hp
      rw [rowExceptions, Finset.mem_union, additionalLeaf, Finset.mem_singleton]
      exact not_or.mpr ⟨hR.2, fun he => hno (he ▸ hR.1)⟩) (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      obtain ⟨hz, hf⟩ := hform p hmem
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 11) (by omega) hf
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

  have hcap := (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))
  have hspecial : (∏ p ∈ exceptionalLeaves, β p) =
      β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263 := by
    unfold exceptionalLeaves
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  simpa only [hspecial, tailBound] using hcap

/-- Exact value of the product used with 7496191 absent. -/
theorem tailBound_eq : tailBound =
    (369098752 / 369098750) * (126877696 / 126877694) * (87228416 / 87228414) *
      (982540877824 / 982540877822) * (21109276672 / 21109276670) *
      (29721861554176 / 29721861554174) * (38974342 / 38974340) * (214358881 / 214358878) := by
  decide +kernel

end OMA.Erdos1052Z11FineLeavesWithout7496191
