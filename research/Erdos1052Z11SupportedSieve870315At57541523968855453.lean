import Erdos1052Z11DivisorsAfterSmallestPairsCore41

namespace OMA.Erdos1052Z11SupportedSieve870315At57541523968855453

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (coreWithSmallestPair)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Add `870315433021320703` to the second 43-prime core. -/
def core : Finset ℕ :=
  insert 870315433021320703 (coreWithSmallestPair 57541523968855453)

/-- The primes remaining in the stated interval for this 44-prime core. -/
def closePrimes : Finset ℕ :=
  {2179742219647188991, 2305843009213693951, 2678296387122728767,
    3110910636713910271, 3192872809704945091, 3290880673428660223}

private def freeList : List ℕ :=
  [907039141, 2147477503, 2147483647, 2618044087, 3429742051,
    16240345087, 27437936767, 165030587263, 2078764168447, 16630113370111,
    237406436816383, 599713149831883, 28770761984442367, 57541523968855453, 870315433021320703]

private def free : Finset ℕ := freeList.toFinset

private def pairProducts : List ℕ :=
  [1947846149637944923, 1947851722486427227]

private def multiplierList : List ℕ := 1 :: (freeList ++ pairProducts)

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ core,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ core, c ∣ q + 1 := by
  decide +kernel

private theorem checked_pairs : ∀ c ∈ free, ∀ d ∈ free,
    c ≠ d → 2 * (c * d) ≤ 3939920873685326189 → c * d ∈ multipliers := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 3939920873685326189) : (∏ c ∈ T, c) ∈ multipliers := by
  have hMin : ∀ c ∈ free, 907039141 ≤ c := by decide
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => hMin c (hT hc)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 3 ≤ 3939920873685326189) (hTwice.trans hBound)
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
  | 2021788113997175083 => 7
  | 2060537564218056703 => 13
  | 2060537567010357247 => 47
  | 2138751062662864627 => 101
  | 2179735982339784703 => 17
  | 2179742218632298495 => 5
  | 2179742219513102335 => 5
  | 2262480433379741695 => 5
  | 2262480463064662015 => 5
  | 2322089316149050975 => 5
  | 2338894017617820343 => 2129
  | 2374668698014621183 => 7
  | 2393367522462777343 => 7
  | 2393367762493571071 => 13
  | 2531827021412040703 => 13
  | 2531827054629639931 => 401
  | 2531827054630928383 => 7
  | 2617337585182048255 => 5
  | 2657371214279868415 => 5
  | 2674146104299738111 => 311419
  | 2678288724455296831 => 47
  | 2678296119666016255 => 5
  | 2678296388204991487 => 9331159
  | 2833239150799827967 => 6737
  | 2833239154639241215 => 5
  | 2997136975717203967 => 67
  | 2997145550619410431 => 309963047
  | 2997145551830515711 => 157
  | 2997145552014884863 => 1427
  | 3110910595897144831 => 7
  | 3170534137668829183 => 7
  | 3265169459770104127 => 19
  | 3290880343386318847 => 31
  | 3481262154441555967 => 7
  | 3481262200117526527 => 17
  | 3598839179625316351 => 5557
  | 3653885419634819071 => 7523
  | 3676950893412139903 => 7
  | 3682646996126033143 => 13
  | 3682657164540772351 => 943967
  | 3682657532293752055 => 5
  | 3682657533781863295 => 5
  | 3682657533874405375 => 5
  | 3682657534008622975 => 5
  | 3895692299275889845 => 5
  | 3895703444972854453 => 2351
  | 3895703832349763455 => 5
  | 3895703837628956671 => 503
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 1969960436842663095 ≤ p ∧ p ≤ 3939920873685326188 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 18).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 62) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 1969960436842663095 ≤ p) (hHi : p ≤ 3939920873685326188) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 3939920873685326189 := Nat.succ_le_succ hHi
  have ha62 : a < 62 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 62 ≤ 3939920873685326189)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb18 : b < 18 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 18 ≤ 3939920873685326189)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha62⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb18)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 1969960436842663095 ≤ p ∧ p ≤ 3939920873685326188 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in this 44-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : core ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ core)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ core)
    (hLo : 1969960436842663095 ≤ p) (hHi : p ≤ 3939920873685326188) :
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

end OMA.Erdos1052Z11SupportedSieve870315At57541523968855453
