import Erdos1052Z11FineLeavesLayerSeven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FineLeavesWithout253755391And428717761

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open private ratio split_product from Erdos1052Z11FineLeaves
open private weightedLeaves valuesUsingRatio allExceptions geometricTail geometric_bound ratio_one
  from Erdos1052Z11FineLeavesLayerSeven

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def omittedLeaves : Finset ℕ := {253755391, 428717761}

private def retainedLeaves : Finset ℕ := valuesUsingRatio \ omittedLeaves

/-- The nine-row tail omitting the two absent unweighted leaves. -/
def tailBound : ℚ := (∏ p ∈ retainedLeaves, ratio p) * geometricTail

private theorem unweighted_bound {R : Finset ℕ}
    (hp : ∀ p ∈ R, p.Prime) (hne : ∀ p ∈ R, p ∉ weightedLeaves)
    (ho : ∀ p ∈ R, p ∉ omittedLeaves)
    (hform : ∀ p ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ p + 1 = 2 ^ k * 11 ^ j) :
    ∏ p ∈ R, ratio p ≤ tailBound := by
  let S := R.filter (fun p => p ∉ retainedLeaves)
  have hβ (p : ℕ) (hpR : p ∈ R) : 1 ≤ ratio p ∧ ratio p ≤ ratio p :=
    ⟨ratio_one (hp p hpR).two_le, le_rfl⟩
  have hTwo : ∀ p ∈ retainedLeaves, 2 ≤ p := by decide
  have hCoarse (p : ℕ) (hpR : p ∈ retainedLeaves) : 1 ≤ ratio p :=
    ratio_one (hTwo p hpR)
  have ht := geometric_bound (R := S)
    (fun p hpS => hp p (Finset.mem_filter.mp hpS).1)
    (fun p hpS => by
      obtain ⟨hpR, hpNo⟩ := Finset.mem_filter.mp hpS
      rw [allExceptions, Finset.mem_union]
      exact not_or.mpr ⟨hne p hpR, fun hv => hpNo (Finset.mem_sdiff.mpr ⟨hv, ho p hpR⟩)⟩)
    (fun p hpS => hform p (Finset.mem_filter.mp hpS).1)
  have hn : 0 ≤ ∏ p ∈ retainedLeaves, ratio p :=
    Finset.prod_nonneg fun p hpR => zero_le_one.trans (hCoarse p hpR)
  exact (split_product ratio hβ hCoarse).trans (mul_le_mul_of_nonneg_left ht hn)

/-- Bound the 11-adic leaves when 253755391 and 428717761 are absent. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hNo253 : 253755391 ∉ L) (hNo428 : 428717761 ∉ L)
    (h43 : 1 ≤ β 43) (h241 : 1 ≤ β 241) (h967 : 1 ≤ β 967)
    (h5323 : 1 ≤ β 5323) (h117127 : 1 ≤ β 117127) (h10307263 : 1 ≤ β 10307263)
    (h7496191 : 1 ≤ β 7496191) (h77948683 : 1 ≤ β 77948683) :
    ∏ p ∈ L, β p ≤
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * tailBound) *
        β 7496191 * β 77948683 := by
  classical
  let R := L.filter (fun p => p ∉ weightedLeaves)
  have hD : ∀ p ∈ weightedLeaves, 1 ≤ β p := by
    intro p hp
    simp only [weightedLeaves, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h43
    · exact h241
    · exact h967
    · exact h5323
    · exact h117127
    · exact h10307263
    · exact h7496191
    · exact h77948683
  have htail := unweighted_bound (R := R)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp hOmit => by
      have hpL := (Finset.mem_filter.mp hp).1
      simp only [omittedLeaves, Finset.mem_insert, Finset.mem_singleton] at hOmit
      rcases hOmit with rfl | rfl
      · exact hNo253 hpL
      · exact hNo428 hpL)
    (fun p hp => by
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
  have hcap := (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))
  have hspecial (T : ℚ) : (∏ p ∈ weightedLeaves, β p) * T =
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * T) * β 7496191 * β 77948683 := by
    unfold weightedLeaves
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  exact hcap.trans (le_of_eq (hspecial tailBound))

end OMA.Erdos1052Z11FineLeavesWithout253755391And428717761
