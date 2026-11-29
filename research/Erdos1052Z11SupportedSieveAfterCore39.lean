import Erdos1052Z11SupportedSieveAfterCore38

namespace OMA.Erdos1052Z11SupportedSieveAfterCore39

open scoped BigOperators
open OMA.Erdos1052Z11SupportedSieveAfterCore38
  (coreWithFirstPair successor_shape_for_core multipliers_cover_for_core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Add the thirteenth exterior prime to the 38-prime core. -/
def coreWith16630113370111 : Finset ℕ := insert 16630113370111 coreWithFirstPair

private def freeList : List ℕ :=
  [228223, 493567, 907039141, 959512447, 2147477503, 2147483647, 2618044087,
    3429742051, 3832102867, 16240345087, 27437936767, 165030587263,
    1965081755647, 2078764168447, 16630113370111]

private def free : Finset ℕ := freeList.toFinset

private def multiplierList : List ℕ := 1 :: 112643341441 :: freeList

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ coreWith16630113370111,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ coreWith16630113370111, c ∣ q + 1 := by
  decide +kernel

private theorem checked_pairs : ∀ c ∈ free, ∀ d ∈ free,
    c ≠ d → 2 * c * d ≤ 337072452383357 →
    (c = 228223 ∧ d = 493567) ∨ (c = 493567 ∧ d = 228223) := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 337072452383357) : (∏ c ∈ T, c) ∈ multipliers := by
  have hEq : insert 1 (insert (228223 * 493567) free) = multipliers := by decide +kernel
  rw [← hEq]
  exact multipliers_cover_for_core hT hBound (by decide) (by decide) checked_pairs

private def witness : ℕ → ℕ
  | 172212270399487 => 17
  | 172659226775551 => 19
  | 172927171248127 => 337
  | 172927194497023 => 19
  | 182930723615551 => 1613
  | 182931246986047 => 7
  | 182931247059967 => 7
  | 193514046488575 => 5
  | 207007214644735 => 5
  | 211600939637053 => 41
  | 212479379543551 => 5898757
  | 212479382331391 => 7
  | 223015467507007 => 7
  | 224771555452927 => 7
  | 224771577995263 => 13
  | 230693563271167 => 31
  | 231651267313663 => 19
  | 236791871799295 => 5
  | 237774860466175 => 5
  | 237774892433407 => 7
  | 251529744971383 => 23
  | 251530464605815 => 5
  | 251530464707455 => 5
  | 251530464722815 => 5
  | 264981765423103 => 223253
  | 266081813561215 => 5
  | 266081813921791 => 7
  | 281474171273215 => 5
  | 281474976579583 => 19
  | 284634920136511 => 7
  | 292159146872383 => 7
  | 292159150705663 => 313
  | 306646267822135 => 5
  | 309060888747775 => 5
  | 309060919743487 => 29
  | 317203649497855 => 5
  | 318520492556287 => 7
  | 325588823724031 => 7
  | 326433850622527 => 19
  | 326940433140991 => 281
  | 326940477095935 => 5
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 168536226191679 ≤ p ∧ p ≤ 337072452383356 ∧ p ≠ 237406436816383 then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 14).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 49) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 168536226191679 ≤ p) (hHi : p ≤ 337072452383356) :
    p = 237406436816383 := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 337072452383357 := Nat.succ_le_succ hHi
  have ha49 : a < 49 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 49 ≤ 337072452383357)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb14 : b < 14 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 14 ≤ 337072452383357)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha49⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb14)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 168536226191679 ≤ p ∧ p ≤ 337072452383356 ∧ p ≠ 237406436816383 :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple prime in this interval with successor factors
in the 39-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith16630113370111 ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWith16630113370111)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith16630113370111)
    (hLo : 168536226191679 ≤ p) (hHi : p ≤ 337072452383356) :
    p = 237406436816383 := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore (by decide) (by decide) core_cover hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers :=
    multipliers_cover hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_succ hHi))
  exact interval_cases (hP p hp).1 ha hD hEq hLo hHi

end OMA.Erdos1052Z11SupportedSieveAfterCore39
