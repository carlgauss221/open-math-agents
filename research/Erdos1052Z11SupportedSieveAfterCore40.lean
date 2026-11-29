import Erdos1052Z11DivisorsAfter16630113370111

namespace OMA.Erdos1052Z11SupportedSieveAfterCore40

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (coreWith237406436816383)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The primes remaining in the interval after the 40-prime core. -/
def closePrimes : Finset ℕ :=
  {599713149831883, 615566369853247, 803437664411293, 899086221811711,
    980207516334337, 1064327255687167}

private def freeList : List ℕ :=
  [228223, 493567, 907039141, 959512447, 2147477503, 2147483647, 2618044087,
    3429742051, 16240345087, 27437936767, 165030587263, 1965081755647,
    2078764168447, 16630113370111, 237406436816383]

private def free : Finset ℕ := freeList.toFinset

private def pairProducts : List ℕ :=
  [112643341441, 207007193876443, 218982809191681, 490103758167169, 490105160369281,
    447684587705947, 473583679928449]

private def multiplierList : List ℕ := 1 :: (freeList ++ pairProducts)

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ coreWith237406436816383,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ coreWith237406436816383, c ∣ q + 1 := by
  decide +kernel

private theorem checked_pairs : ∀ c ∈ free, ∀ d ∈ free,
    c ≠ d → 2 * (c * d) ≤ 1161941703726795 → c * d ∈ multipliers := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 1161941703726795) : (∏ c ∈ T, c) ∈ multipliers := by
  have hMin : ∀ c ∈ free, 228223 ≤ c := by decide
  have hProduct : 228223 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => hMin c (hT hc)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (228223 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 228223 ^ 3 ≤ 1161941703726795) (hTwice.trans hBound)
  have hCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    decide
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton]
    apply List.mem_toFinset.mpr
    simp only [multiplierList, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (List.mem_toFinset.mp (hT (Finset.mem_singleton_self _))))
  · obtain ⟨c, d, hne, rfl⟩ := Finset.card_eq_two.mp hTwo
    have hc := hT (Finset.mem_insert_self c {d})
    have hd := hT (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    have hout : c ∉ ({d} : Finset ℕ) := by simpa using hne
    rw [Finset.prod_insert hout, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs c hc d hd hne hBound

private def witness : ℕ → ℕ
  | 584318242788763 => 7
  | 584318301390031 => 13
  | 602202806239231 => 3881
  | 618121756407187 => 43
  | 618121831399423 => 13
  | 618121839509503 => 7
  | 638998433882335 => 5
  | 648772269111295 => 5
  | 653880888590335 => 5
  | 673894595821567 => 107
  | 688849081597951 => 107
  | 691708684992511 => 1409
  | 691708777988095 => 5
  | 731722894462207 => 8147
  | 731724987944191 => 23
  | 731724988239871 => 19
  | 731724988284883 => 17
  | 759499667166481 => 17
  | 774056185954303 => 7
  | 828028858578943 => 7
  | 846403758548215 => 5
  | 849917518174207 => 7
  | 849917529325567 => 967
  | 878622846588211 => 19
  | 892061870028031 => 2711
  | 895369175411893 => 7
  | 899086311981055 => 5
  | 922774253084671 => 13
  | 926605069254655 => 5
  | 947167359856897 => 1114063
  | 947167487197183 => 7
  | 951099441864703 => 2699
  | 951099569733631 => 17
  | 980210320738561 => 11
  | 1006118979885535 => 5
  | 1006121858423263 => 19
  | 1006121858829823 => 47
  | 1006121858891263 => 29
  | 1059927061692415 => 5
  | 1064327254244863 => 7
  | 1125896685092863 => 1381
  | 1125899906318335 => 5
  | 1138539680546047 => 13
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 580970851863398 ≤ p ∧ p ≤ 1161941703726794 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 15).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 51) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 580970851863398 ≤ p) (hHi : p ≤ 1161941703726794) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 1161941703726795 := Nat.succ_le_succ hHi
  have ha51 : a < 51 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 51 ≤ 1161941703726795)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb15 : b < 15 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 15 ≤ 1161941703726795)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha51⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb15)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 580970851863398 ≤ p ∧ p ≤ 1161941703726794 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in the 40-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith237406436816383 ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWith237406436816383)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith237406436816383)
    (hLo : 580970851863398 ≤ p) (hHi : p ≤ 1161941703726794) :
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

end OMA.Erdos1052Z11SupportedSieveAfterCore40
