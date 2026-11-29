import Erdos1052Z11ExteriorCore46Certificates

namespace OMA.Erdos1052Z11Core46SieveData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (candidateCutoffs closePrimes)
open OMA.Erdos1052Z11ExteriorCore46Certificates (core46 outerLimit)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- The lower abundance cutoff for each pair of core parameters. -/
def lowerCutoff (b c : ℕ) : ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then
      106055467963126275282
    else
      41375604645159788762
  else
    if c = 25364273089539473407 then
      106055456026397033261
    else
      41375602828356319859

theorem lowerCutoff_eq {b c N : ℕ} (hb : b ∈ partners)
    (hCut : (c, N) ∈ candidateCutoffs b) : lowerCutoff b c = N := by
  have hCheck : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b, lowerCutoff b t.1 = t.2 := by
    decide +kernel
  exact hCheck b hb (c, N) hCut

private def freeList (b c : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then
      [907039141, 2147477503, 2618044087, 3429742051, 27437936767,
      165030587263, 1965081755647, 2078764168447, 237406436816383,
      599713149831883, 28770761984442367, 57541523965341613,
      870315433021320703, 2179742219647188991, 25364273089539473407]
    else
      [907039141, 2147477503, 2147483647, 2618044087, 27437936767,
      165030587263, 1965081755647, 2078764168447, 237406436816383,
      599713149831883, 28770761984442367, 57541523965341613,
      870315433021320703, 2179742219647188991, 40509232342592651263]
  else
    if c = 25364273089539473407 then
      [907039141, 2147477503, 2618044087, 3429742051, 16240345087, 27437936767,
      165030587263, 2078764168447, 237406436816383, 599713149831883,
      28770761984442367, 57541523968855453, 870315433021320703,
      2179742219647188991, 25364273089539473407]
    else
      [907039141, 2147477503, 2147483647, 2618044087, 16240345087, 27437936767,
      165030587263, 2078764168447, 237406436816383, 599713149831883,
      28770761984442367, 57541523968855453, 870315433021320703,
      2179742219647188991, 40509232342592651263]

private def free (b c : ℕ) : Finset ℕ := (freeList b c).toFinset

private def pairProducts (b c : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then
      [1947846149637944923, 2374668459772609267, 3110910283790618191,
      24887282595951997147, 149689202109757061083, 1782406067636826779227,
      1885520465689746184027, 5622190778694674761, 7365293895615578653,
      58922351935869052801, 354399473454170844289, 4219968861807675709441,
      4464099285782434947841, 8979215896555802437, 71833728112324246729,
      432057353158034663881, 5144670670843207209289, 5442296239470140322889,
      94105045522458889117, 566012344837136096413, 6739723530995422611997,
      7129624882634723264797, 4528098817943069598721]
    else
      [1947846149637944923, 1947851722486427227, 2374668459772609267,
      24887282595951997147, 149689202109757061083, 1782406067636826779227,
      1885520465689746184027, 4611672819992893441, 5622190778694674761,
      58922351935869052801, 354399473454170844289, 4219968861807675709441,
      5622206863957545289, 58922520514552549249, 354400487402098988161,
      4219980935269982404609, 71833728112324246729, 432057353158034663881]
  else
    if c = 25364273089539473407 then
      [1947846149637944923, 2374668459772609267, 3110910283790618191,
      14730628657256050267, 24887282595951997147, 149689202109757061083,
      1885520465689746184027, 5622190778694674761, 7365293895615578653,
      34875775715289077761, 58922351935869052801, 354399473454170844289,
      4464099285782434947841, 8979215896555802437, 42517939425859850569,
      71833728112324246729, 432057353158034663881, 5442296239470140322889,
      55700194467635153437, 94105045522458889117, 566012344837136096413,
      7129624882634723264797, 445601561571365113729, 2680153687061386826881,
      4528098817943069598721]
    else
      [1947846149637944923, 1947851722486427227, 2374668459772609267,
      14730628657256050267, 24887282595951997147, 149689202109757061083,
      1885520465689746184027, 4611672819992893441, 5622190778694674761,
      34875775715289077761, 58922351935869052801, 354399473454170844289,
      5622206863957545289, 34875875495969292289, 58922520514552549249,
      354400487402098988161, 42517939425859850569, 71833728112324246729,
      432057353158034663881, 445601561571365113729, 2680153687061386826881]

/-- The allowed odd cofactors apart from powers of 11 in each interval. -/
def multiplierList (b c : ℕ) : List ℕ := 1 :: (freeList b c ++ pairProducts b c)

private theorem free_data :
    ∀ b ∈ partners, ∀ c ∈ closePrimes,
      free b c ⊆ core46 b c ∧ 11 ∉ free b c ∧
      ∀ q ∈ core46 b c, q = 5 ∨ q = 61 ∨ q ∈ free b c ∨ ∃ r ∈ core46 b c, q ∣ r + 1 := by
  decide +kernel

private theorem free_lower :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ q ∈ free b c, 907039141 ≤ q := by
  decide +kernel

private theorem checked_pairs :
    ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ q ∈ free b c, ∀ r ∈ free b c,
        q ≠ r → 2 * (q * r) ≤ outerLimit c → q * r ∈ (multiplierList b c).toFinset := by
  decide +kernel

private theorem multipliers_cover {b c : ℕ} {T : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hT : T ⊆ free b c)
    (hBound : 2 * (∏ q ∈ T, q) ≤ outerLimit c) :
    (∏ q ∈ T, q) ∈ (multiplierList b c).toFinset := by
  have hProduct : 907039141 ^ T.card ≤ ∏ q ∈ T, q := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun q hq => free_lower b hb c hc q (hT hq)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    have hImpossible : ¬ 2 * 907039141 ^ 3 ≤ outerLimit c := by
      unfold outerLimit
      split_ifs <;> decide +kernel
    exact hImpossible (hTwice.trans hBound)
  have hCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact List.mem_toFinset.mpr List.mem_cons_self
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton]
    apply List.mem_toFinset.mpr
    simp only [multiplierList, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (List.mem_toFinset.mp (hT (Finset.mem_singleton_self _))))
  · obtain ⟨q, r, hne, rfl⟩ := Finset.card_eq_two.mp hTwo
    have hq := hT (Finset.mem_insert_self q {r})
    have hr := hT (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
    have hout : q ∉ ({r} : Finset ℕ) := by simpa using hne
    rw [Finset.prod_insert hout, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs b hb c hc q hq r hr hne hBound

/-- The successor of a bounded exterior prime has a certified multiplier
when its odd prime factors apart from 11 all lie in the core. -/
theorem shape_in_multipliers {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCore : core46 b c ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ core46 b c)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ core46 b c)
    (hHi : p < outerLimit c) :
    ∃ a j d : ℕ, 0 < a ∧ d ∈ (multiplierList b c).toFinset ∧ p + 1 = 2 ^ a * 11 ^ j * d := by
  obtain ⟨hFree, hEleven, hCover⟩ := free_data b hb c hc
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hEleven hCover hp hpOut hFactors
  let d := ∏ q ∈ T, q
  have hTwo : 2 ≤ 2 ^ a * 11 ^ j :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ (multiplierList b c).toFinset :=
    multipliers_cover hb hc hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_of_lt hHi))
  exact ⟨a, j, d, ha, hD, hEq⟩

end OMA.Erdos1052Z11Core46SieveData
