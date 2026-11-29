import Erdos1052Z11SieveAfter1714871047
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SieveAfter2147483647

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open private available multipliers multiplierList successor_shape from Erdos1052Z11SieveAfter10307263

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem multipliers_cover : ∀ T ∈ available.powerset,
    2 * (∏ c ∈ T, c) ≤ 3832102868 → (∏ c ∈ T, c) ∈ multipliers := by
  decide +kernel

private def factorRows : List (ℕ × ℕ) := [
  (2430118503, 3),
  (2490492663, 3),
  (2494357645, 5),
  (2494357887, 3),
  (2570703871, 37),
  (2578602927, 3),
  (2627750707, 17),
  (2634570751, 199),
  (2638659231, 3),
  (2638659327, 3),
  (2638659583, 7),
  (2727778303, 67),
  (2769501183, 3),
  (2779769343, 3),
  (2786983935, 3),
  (2791301325, 3),
  (2791309311, 3),
  (2952781567, 307),
  (2952790015, 5),
  (3429742095, 3),
  (3534717823, 7),
  (3545579025, 3),
  (3622534783, 7),
  (3628156443, 3),
  (3628156575, 3),
  (3628156927, 3631),
  (3739205631, 3),
  (3750695167, 43),
  (3808064127, 3),
  (3816260043, 3),
  (3822182847, 3)
]

private def witness (p : ℕ) : ℕ :=
  (((factorRows.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def cell (p : ℕ) : Bool :=
  if 2147483647 < p ∧ p ≤ 3832102867 ∧ p ≠ 2618044087 ∧ p ≠ 3529240471 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 9).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 32) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hlo : 2147483647 < p) (hhi : p ≤ 3832102867) :
    p = 2618044087 ∨ p = 3529240471 := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hP : p + 1 ≤ 3832102868 := Nat.succ_le_succ hhi
  have ha32 : a < 32 := by
    by_contra! h
    have hle : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 32 ≤ 3832102868)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hle.trans hP))
  have hb9 : b < 9 := by
    by_contra! h
    have hTwo : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hle : 2 * 11 ^ b ≤ p + 1 := by
      rw [hform]
      exact (Nat.mul_le_mul_right (11 ^ b) hTwo).trans (Nat.le_mul_of_pos_right _ hdPos)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 9 ≤ 3832102868)
      ((Nat.mul_le_mul_left 2 hpow).trans (hle.trans hP))
  have hrow := checked ⟨a, ha32⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb9)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  obtain ⟨h₁, h₂⟩ := not_or.mp hbad
  have hcond : 2147483647 < p ∧ p ≤ 3832102867 ∧ p ≠ 2618044087 ∧ p ≠ 3529240471 :=
    ⟨hlo, hhi, h₁, h₂⟩
  have hD : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors in the core
apart from 2 and 11 are 2618044087 and 3529240471. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWith103)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith103)
    (hlo : 2147483647 < p) (hhi : p ≤ 3832102867) :
    p = 2618044087 ∨ p = 3529240471 := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ := successor_shape hP E hm4 he4 hC hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers :=
    multipliers_cover T (Finset.mem_powerset.mpr hT)
      ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_succ hhi))
  exact interval_cases (hP p hp).1 ha hD hEq hlo hhi

end OMA.Erdos1052Z11SieveAfter2147483647
