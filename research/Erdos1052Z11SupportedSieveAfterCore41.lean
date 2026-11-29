import Erdos1052Z11DivisorsAfterCore40

namespace OMA.Erdos1052Z11SupportedSieveAfterCore41

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (coreWith237406436816383)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Extend the 40-prime core by its smallest exterior candidate. -/
def coreWith599713149831883 : Finset ℕ := insert 599713149831883 coreWith237406436816383

/-- The candidates remaining in the stated interval for the 41-prime core. -/
def closePrimes : Finset ℕ :=
  {28770761984442367, 30435183178022911, 32195899484536831, 39559792410060031,
    40895899768469503, 41848381068258511, 46830399228428287,
    57541523965341613, 57541523968855453}

private def freeList : List ℕ :=
  [907039141, 959512447, 2147477503, 2147483647, 2618044087, 3429742051,
    16240345087, 27437936767, 165030587263, 1965081755647, 2078764168447,
    16630113370111, 237406436816383, 599713149831883]

private def free : Finset ℕ := freeList.toFinset

private def multiplierList : List ℕ := 1 :: freeList

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ coreWith599713149831883,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ coreWith599713149831883, c ∣ q + 1 := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 57541523968884733) : (∏ c ∈ T, c) ∈ multipliers := by
  have hMin : ∀ c ∈ free, 907039141 ≤ c := by decide
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => hMin c (hT hc)
  have hCard : T.card ≤ 1 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 2 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 2 ≤ 57541523968884733) (hTwice.trans hBound)
  by_cases hZero : T.card = 0
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    decide
  have hOne : T.card = 1 := by omega
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hOne
  rw [Finset.prod_singleton]
  exact List.mem_toFinset.mpr
    (List.mem_cons_of_mem 1 (List.mem_toFinset.mp (hT (Finset.mem_singleton_self c))))

private def witness : ℕ → ℕ
  | 18698185399832575 => 5
  | 18698185645162495 => 5
  | 19190820794620255 => 5
  | 19329702624940663 => 35159
  | 19625361140616703 => 23
  | 19779896879857663 => 743
  | 19779898863583231 => 15958399
  | 20924187721023487 => 17
  | 20924190534139903 => 227
  | 21630889133735935 => 5
  | 21961745572560895 => 5
  | 22134617557481791 => 467
  | 22134680885311807 => 109
  | 22134680894256127 => 23
  | 22134680895607807 => 37
  | 23415199593387007 => 7
  | 23415199625117695 => 5
  | 24769727072043007 => 3631
  | 24769797939003391 => 37
  | 25710004924769791 => 29
  | 25710005262098431 => 1865671
  | 26387378592602851 => 499
  | 26984871568347967 => 101
  | 27197358209804287 => 19
  | 27197360937426943 => 29
  | 28770758116407295 => 5
  | 28770761606955007 => 9967
  | 29742472558886911 => 99829
  | 30197400162271231 => 487
  | 30388023912497023 => 79
  | 30435099141537463 => 73
  | 30435186217303735 => 5
  | 30435186229602175 => 5
  | 30435186231460735 => 5
  | 32195895156015103 => 379187
  | 32195899440907135 => 5
  | 34058374724059135 => 5
  | 34058472166129663 => 7
  | 34058472179892223 => 7
  | 34058472181987327 => 241
  | 35351256771558463 => 193
  | 35351257235385343 => 7
  | 36028797018963967 => 23
  | 37104198406478455 => 5
  | 37396367538480895 => 5
  | 37396371288962047 => 6421
  | 39559797209563135 => 5
  | 39559797728608255 => 5
  | 41521425223122943 => 7
  | 41783532879683407 => 9391
  | 41848376869781503 => 7
  | 41848381065702991 => 13
  | 44269355839520767 => 43
  | 44269361731247311 => 18911
  | 44269361791238143 => 7
  | 46830265245581311 => 13
  | 46830399247351807 => 163
  | 46830399250232575 => 5
  | 48607978060892887 => 7
  | 48607978698654847 => 113
  | 49539595901075455 => 5
  | 51420005365411231 => 19
  | 51420010522322815 => 5
  | 54394714563832543 => 47
  | 54394721163149311 => 7
  | 54394721876836351 => 23
  | 56231862181645567 => 2411
  | 57091959681794047 => 51554563
  | 57452357709564685 => 5
  | 57541518195949567 => 13
  | 57541523966787583 => 79
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 18589815406699472 ≤ p ∧ p ≤ 57541523968884732 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 16).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 56) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 18589815406699472 ≤ p) (hHi : p ≤ 57541523968884732) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 57541523968884733 := Nat.succ_le_succ hHi
  have ha56 : a < 56 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 56 ≤ 57541523968884733)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb16 : b < 16 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 16 ≤ 57541523968884733)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha56⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb16)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 18589815406699472 ≤ p ∧ p ≤ 57541523968884732 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in the 41-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith599713149831883 ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWith599713149831883)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith599713149831883)
    (hLo : 18589815406699472 ≤ p) (hHi : p ≤ 57541523968884732) :
    p ∈ closePrimes := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore (by decide) (by decide) core_cover hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers :=
    multipliers_cover hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_succ hHi))
  exact interval_cases (hP p hp).1 ha hD hEq hLo hHi

end OMA.Erdos1052Z11SupportedSieveAfterCore41
