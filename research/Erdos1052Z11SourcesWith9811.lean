import Erdos1052Z11CutoffWith9811
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourcesWith9811

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core additional_ge_92300_of_balance)
open private small_supported_dvd from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def allowedCofactors : ℕ := 2 ^ 10 * 11 ^ 3

private def checkCell (r : ℕ) (divisors : Array ℕ) (k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ allowedCofactors ∧ 92300 ≤ 2 * r * k - 1 then
    let p := 2 * r * k - 1
    let d := divisors.getD k 0
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem source_bound {r limit p : ℕ} {divisors : Array ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hlo : 92300 ≤ p)
    (hr : Nat.Coprime 2 r) (hlim : limit ≤ r) (hsmall : limit < 1784)
    (hd : r ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → r ≤ q)
    (checked : (List.range limit).all (checkCell r divisors) = true) :
    2 * r * limit - 1 ≤ p := by
  by_contra! ht
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hr
    (two_dvd_succ (hp.odd_of_ne_two hp2)) hd
  have hkpos : 0 < k := by
    by_contra! h
    have eq : k = 0 := by omega
    simp [eq] at hk
  have hklim : k < limit := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (2 * r) h
    omega
  have hkd : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hsupport : k ∣ allowedCofactors := by
    refine small_supported_dvd hkpos (hklim.trans hsmall) (by decide) (by decide) (by decide) ?_
    intro q hq hqk
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    by_cases hq11 : q = 11
    · exact Or.inr (Or.inl hq11)
    have hrq := hmin q hq hq2 hq11 (hqk.trans hkd)
    have hqLe := Nat.le_of_dvd hkpos hqk
    omega
  have hpEq : 2 * r * k - 1 = p := by omega
  have hrow := List.all_eq_true.mp checked k (List.mem_range.mpr hklim)
  have div : 1 < divisors.getD k 0 ∧ divisors.getD k 0 < p ∧ divisors.getD k 0 ∣ p :=
    of_decide_eq_true (by simpa [checkCell, hpEq, hkpos, hsupport, hlo] using hrow)
  exact Nat.not_prime_of_dvd_of_lt div.2.2 div.1 div.2.1 hp

private theorem source_outside {r p : ℕ} (hr : r = 8191 ∨ r = 9811)
    (hd : r ∣ p + 1) : p ∉ core := by
  intro hp
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hr with rfl | rfl <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> norm_num at hd

private def divisors8191 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0]

/-- An assigned simple source of 8191 in the core including 9811
has size at least 262111. -/
theorem assigned_source8191_ge {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hp : p ∈ P) (hd : 8191 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 8191 ≤ q) :
    262111 ≤ p := by
  have hlo := additional_ge_92300_of_balance hP E hC hp (source_outside (Or.inl rfl) hd)
  exact source_bound (limit := 16) (divisors := divisors8191) (hP p hp).1 (hP p hp).2 hlo
    (by decide) (by decide) (by decide) hd hmin (by decide +kernel)

private def divisors9811 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- An assigned simple source of 9811 in the core including 9811
has size at least 2374261. -/
theorem assigned_source9811_ge {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hp : p ∈ P) (hd : 9811 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 9811 ≤ q) :
    2374261 ≤ p := by
  have hlo := additional_ge_92300_of_balance hP E hC hp (source_outside (Or.inr rfl) hd)
  exact source_bound (limit := 121) (divisors := divisors9811) (hP p hp).1 (hP p hp).2 hlo
    (by decide) (by decide) (by decide) hd hmin (by decide +kernel)

end OMA.Erdos1052Z11SourcesWith9811
