import Erdos1052Z11SupportedSieveAfterCore41

namespace OMA.Erdos1052Z11SupportedSieveAfter57541523968855453

open scoped BigOperators
open OMA.Erdos1052Z11SupportedSieveAfterCore41 (coreWith599713149831883)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Extend the 41-prime core by the two paired exterior candidates. -/
def core : Finset ℕ :=
  insert 57541523968855453 (insert 28770761984442367 coreWith599713149831883)

/-- The candidates remaining in the stated interval for this 43-prime core. -/
def closePrimes : Finset ℕ := {749284243929300991, 870315433021320703}

private def freeList : List ℕ :=
  [907039141, 959512447, 2147477503, 2147483647, 2618044087, 3429742051,
    16240345087, 27437936767, 165030587263, 2078764168447, 16630113370111, 237406436816383,
    599713149831883, 28770761984442367, 57541523968855453]

private def free : Finset ℕ := freeList.toFinset

private def multiplierList : List ℕ := 1 :: freeList

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ core,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ core, c ∣ q + 1 := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 1207267919864204193) : (∏ c ∈ T, c) ∈ multipliers := by
  have hMin : ∀ c ∈ free, 907039141 ≤ c := by decide
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => hMin c (hT hc)
  have hCard : T.card ≤ 1 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 2 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 2 ≤ 1207267919864204193) (hTwice.trans hBound)
  by_cases hZero : T.card = 0
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    decide
  have hOne : T.card = 1 := by omega
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hOne
  rw [Finset.prod_singleton]
  exact List.mem_toFinset.mpr
    (List.mem_cons_of_mem 1 (List.mem_toFinset.mp (hT (Finset.mem_singleton_self c))))

private def witness : ℕ → ℕ
  | 632956678560960511 => 83
  | 632956755353010175 => 5
  | 632956763657732095 => 5
  | 654334396295512063 => 509
  | 664342803569967103 => 479
  | 668536526074934527 => 29
  | 669572181113824207 => 4787
  | 669574029916504063 => 13
  | 669574096780682191 => 7
  | 669574097051247871 => 7
  | 708309693432332287 => 29
  | 708309787699956991 => 2351
  | 708309788659810303 => 1013
  | 749286387654852607 => 7
  | 749286387957628927 => 7
  | 749286388003721215 => 5
  | 777727648974286207 => 127
  | 777727659178477567 => 7
  | 792633534417207295 => 5
  | 816292364942526031 => 7
  | 822720085846579711 => 7
  | 822720168357165055 => 5
  | 870315538610388991 => 337
  | 870315550029381631 => 7
  | 899709794906329087 => 16660913
  | 913471354908704767 => 7
  | 919237723353034975 => 5
  | 920661749031508285 => 5
  | 920664291135193087 => 7
  | 920664383073438013 => 17
  | 920664383445465823 => 37
  | 920664383468601343 => 11
  | 920664383502155743 => 11
  | 973925828469456895 => 5
  | 973925958087440863 => 11489
  | 973925959407239167 => 7
  | 1030265835402788863 => 29
  | 1030268783025422335 => 5
  | 1030268783441739775 => 5
  | 1030268783505116671 => 6907
  | 1069375517339643535 => 5
  | 1069375531370406655 => 5
  | 1089871108346740735 => 5
  | 1089871109823660031 => 7
  | 1122402001795973293 => 1087
  | 1131240118039047103 => 211
  | 1131240231491101951 => 37
  | 1152918205535092735 => 5
  | 1152921504069976063 => 17
  | 1196683720404315967 => 43
  | 1196683865589284863 => 7
  | 1196683881290399743 => 43
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 603633959932102097 ≤ p ∧ p ≤ 1207267919864204192 ∧ p ∉ closePrimes then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 18).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 61) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 603633959932102097 ≤ p) (hHi : p ≤ 1207267919864204192) :
    p ∈ closePrimes := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 1207267919864204193 := Nat.succ_le_succ hHi
  have ha61 : a < 61 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 61 ≤ 1207267919864204193)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb18 : b < 18 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 18 ≤ 1207267919864204193)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha61⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb18)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hcond : 603633959932102097 ≤ p ∧ p ≤ 1207267919864204192 ∧ p ∉ closePrimes :=
    ⟨hLo, hHi, hbad⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only exterior simple primes in this interval with successor factors
in this 43-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : core ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ core)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ core)
    (hLo : 603633959932102097 ≤ p) (hHi : p ≤ 1207267919864204192) :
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

end OMA.Erdos1052Z11SupportedSieveAfter57541523968855453
