import Erdos1052Z11DivisorsAfter870315433021320703

namespace OMA.Erdos1052Z11SupportedSieve217974At57541523968855453

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter870315433021320703 (coreWith870315433021320703)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Add `2179742219647188991` to the second 44-prime core. -/
def core : Finset ℕ :=
  insert 2179742219647188991 (coreWith870315433021320703 57541523968855453)

/-- The primes remaining in the stated interval for this 45-prime core. -/
def closePrimes : Finset ℕ :=
  {25364273089539473407, 40509232342592651263}

private def freeList : List ℕ :=
  [907039141, 2147477503, 2147483647, 2618044087, 3429742051,
    16240345087, 27437936767, 165030587263, 2078764168447, 237406436816383,
    599713149831883, 28770761984442367, 57541523968855453, 870315433021320703, 2179742219647188991]

private def free : Finset ℕ := freeList.toFinset

private def pairProducts : List ℕ :=
  [1947846149637944923, 1947851722486427227, 2374668459772609267,
    3110910283790618191, 14730628657256050267, 4611672819992893441,
    5622190778694674761, 7365293895615578653, 5622206863957545289,
    7365314967950739997, 8979215896555802437]

private def multiplierList : List ℕ := 1 :: (freeList ++ pairProducts)

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ core,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ core, c ∣ q + 1 := by
  decide +kernel

private theorem checked_pairs : ∀ c ∈ free, ∀ d ∈ free,
    c ≠ d → 2 * (c * d) ≤ 40937834332561810275 → c * d ∈ multipliers := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 40937834332561810275) : (∏ c ∈ T, c) ∈ multipliers := by
  have hMin : ∀ c ∈ free, 907039141 ≤ c := by decide
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => hMin c (hT hc)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 3 ≤ 40937834332561810275) (hTwice.trans hBound)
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
  | 21426371077923699007 => 643
  | 21426371106959261695 => 5
  | 22150030472945598463 => 127
  | 22488827466302357503 => 7
  | 22665848378861355007 => 1321353223
  | 22665913226559291391 => 193
  | 22665913235718275071 => 16087
  | 23526261381472157791 => 7
  | 23526261690148946431 => 2657
  | 23977164383628296191 => 13
  | 23977164416120520703 => 7
  | 24692844039511412467 => 409
  | 24887282270324945527 => 7
  | 24887282596859036287 => 236153
  | 24887285092804242943 => 2903
  | 25364200521772040191 => 380268773
  | 26327045042964267007 => 7
  | 26327045388388794367 => 23
  | 27020675678825320447 => 53
  | 27216221295916454911 => 43
  | 27632508485988319231 => 79
  | 27806941131429308023 => 7
  | 27850093856682262495 => 5
  | 27850094806839590911 => 23
  | 27850097599225341175 => 5
  | 27850097599925190655 => 5
  | 27850097600940211255 => 5
  | 29461257314512100533 => 5471
  | 29461259885521928191 => 7
  | 29461260232145086135 => 5
  | 29461260272053991935 => 5
  | 29461260272068984831 => 56713
  | 30456291900300197887 => 23
  | 30922137766165741567 => 967
  | 31117336486396952575 => 5
  | 31165541520934363135 => 5
  | 31165627574295461887 => 53
  | 31165630686519025663 => 31
  | 31165630699112628223 => 17
  | 32348609399524216963 => 41
  | 32348609823954801343 => 43
  | 32968601027488907263 => 7
  | 32968601072165715967 => 85781161
  | 34220013570681174895 => 5
  | 34220017002605834047 => 17
  | 34875775717436555263 => 22483
  | 34875875498116775935 => 5
  | 34875875512209637375 => 5
  | 36199686934075867135 => 5
  | 36199687409034592255 => 5
  | 36893382559943147527 => 342553
  | 36893488147419103231 => 31
  | 37153429058384815615 => 5
  | 37422304281885125503 => 29
  | 37994699168233938943 => 151
  | 38293879052938110931 => 7
  | 38293880359404437503 => 233
  | 38293884199897137151 => 53
  | 40509232874074238911 => 7
  | 40509232874094854143 => 5009
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 20468917166280905138 ≤ p ∧ p ≤ 40937834332561810274 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 19).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 66) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 20468917166280905138 ≤ p) (hHi : p ≤ 40937834332561810274) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 40937834332561810275 := Nat.succ_le_succ hHi
  have ha66 : a < 66 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 66 ≤ 40937834332561810275)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb19 : b < 19 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 19 ≤ 40937834332561810275)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha66⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb19)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 20468917166280905138 ≤ p ∧ p ≤ 40937834332561810274 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in this 45-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : core ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ core)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ core)
    (hLo : 20468917166280905138 ≤ p) (hHi : p ≤ 40937834332561810274) :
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

end OMA.Erdos1052Z11SupportedSieve217974At57541523968855453
