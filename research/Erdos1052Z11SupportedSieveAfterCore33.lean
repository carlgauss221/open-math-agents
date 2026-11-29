import Erdos1052Z11AfterMissing1714871047
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SupportedSieveAfterCore33

open scoped BigOperators
open OMA.Erdos1052Z11AfterMissing1714871047 (coreThroughTwelfth)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private def freeList : List ℕ :=
  [228223, 493567, 738197503, 907039141, 959512447, 1289301463, 2147477503,
    2147483647, 2618044087, 3429742051, 3832102867]

private def free : Finset ℕ := freeList.toFinset

private def multiplierList : List ℕ := 1 :: freeList

private def multipliers : Finset ℕ := multiplierList.toFinset

private theorem core_cover : ∀ c ∈ coreThroughTwelfth,
    c = 5 ∨ c = 61 ∨ c ∈ free ∨ ∃ q ∈ coreThroughTwelfth, c ∣ q + 1 := by
  decide +kernel

private theorem multipliers_cover {T : Finset ℕ} (hT : T ⊆ free)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 38045806385) : (∏ c ∈ T, c) ∈ multipliers := by
  by_cases hEmpty : T = ∅
  · subst T
    simpa only [Finset.prod_empty] using (by decide : 1 ∈ multipliers)
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hPositive : ∀ x ∈ free, 0 < x := by decide
  have hPos : 0 < ∏ x ∈ T, x := Finset.prod_pos fun x hx => hPositive x (hT hx)
  have hPair : ∀ x ∈ free, ∀ y ∈ free, x ≠ y → 38045806385 < 2 * x * y := by
    decide +kernel
  have hUnique (d : ℕ) (hd : d ∈ T) : d = c := by
    by_contra hne
    have hsub : ({d, c} : Finset ℕ) ⊆ T := Finset.insert_subset hd (Finset.singleton_subset_iff.mpr hc)
    have hne' : d ∉ ({c} : Finset ℕ) := by simpa using hne
    have hprod : d * c ∣ ∏ x ∈ T, x := by
      simpa only [Finset.prod_insert hne', Finset.prod_singleton] using
        (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub)
    have hle : 2 * d * c ≤ 38045806385 := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hPos hprod)).trans hBound
    exact (not_le_of_gt (hPair d (hT hd) c (hT hc) hne)) hle
  have hEq : T = {c} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, hUnique⟩
  rw [hEq, Finset.prod_singleton]
  exact List.mem_toFinset.mpr (List.mem_cons_of_mem 1 (List.mem_toFinset.mp (hT hc)))

/-- When the other prime factors of the successor lie in the core, its odd
part away from 11 is a squarefree product of the unused factors. -/
private theorem successor_shape {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : coreThroughTwelfth ⊆ P) (hp : p ∈ P) (hpOut : p ∉ coreThroughTwelfth)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreThroughTwelfth) :
    ∃ a b : ℕ, 0 < a ∧ ∃ T ⊆ free,
      p + 1 = 2 ^ a * 11 ^ b * ∏ c ∈ T, c := by
  classical
  obtain ⟨_, _, F3, F4, _, F6, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  have hAllowed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ free := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcC := hFactors c hc hc2 hc11 hcd
    rcases core_cover c hcC with rfl | rfl | hcFree | ⟨q, hq, hqd⟩
    · exact (F4 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hp hcd).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hcd).elim
    · exact hcFree
    · have hpEq := F3 c hc hc2 hc11' p hp q (hC hq) hcd hqd
      exact (hpOut (hpEq ▸ hq)).elim
  let S := insert 2 (insert 11 free)
  have hSupp : (p + 1).primeFactors ⊆ S := by
    intro c hc
    obtain ⟨hcPrime, hcd, _⟩ := Nat.mem_primeFactors.mp hc
    by_cases htwo : c = 2
    · exact Finset.mem_insert.mpr (Or.inl htwo)
    by_cases heleven : c = 11
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl heleven)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAllowed c hcPrime htwo heleven hcd))
  have hAvailable : free ⊆ coreThroughTwelfth := by decide
  let T := free.filter (fun c => c ∣ p + 1)
  have hpow : (∏ c ∈ free, c ^ (p + 1).factorization c) = ∏ c ∈ T, c := by
    rw [show T = free.filter (fun c => c ∣ p + 1) by rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro c hc
    split_ifs with hd
    · have hcp := (hP c (hC (hAvailable hc))).1
      have hc2 := (hP c (hC (hAvailable hc))).2
      have hc11 : c ∉ ({11} : Finset ℕ) := by
        have hn : ∀ r ∈ free, r ∉ ({11} : Finset ℕ) := by decide
        exact hn c hc
      have hlo := (hcp.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hd
      have hhi : (p + 1).factorization c < 2 := by
        by_contra! h
        have hdvd := (hcp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
        exact F6 c hcp hc2 hc11 p hp (by simpa only [pow_two] using hdvd)
      have heq := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
      rw [heq, pow_one]
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  have hE : p + 1 = ∏ c ∈ S, c ^ (p + 1).factorization c := by
    calc
      p + 1 = ∏ c ∈ (p + 1).primeFactors, c ^ (p + 1).factorization c :=
        (Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero p)).symm
      _ = ∏ c ∈ S, c ^ (p + 1).factorization c := by
        apply Finset.prod_subset hSupp
        intro c _ hcNot
        have hzero := Finsupp.notMem_support_iff.mp
          (show c ∉ (p + 1).factorization.support by simpa only [Nat.support_factorization] using hcNot)
        rw [hzero, pow_zero]
  have hTwo : 2 ∣ p + 1 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have ha : 0 < (p + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hTwo
  refine ⟨(p + 1).factorization 2, (p + 1).factorization 11, ha, T, Finset.filter_subset _ _, ?_⟩
  calc
    p + 1 = ∏ c ∈ S, c ^ (p + 1).factorization c := hE
    _ = 2 ^ (p + 1).factorization 2 * 11 ^ (p + 1).factorization 11 * ∏ c ∈ T, c := by
      simp only [S, Finset.prod_insert (by decide : 2 ∉ insert 11 free),
        Finset.prod_insert (by decide : 11 ∉ free), hpow, mul_assoc]

private def witness : ℕ → ℕ
  | 10282815487 => 7
  | 10314411703 => 73
  | 10511002831 => 7
  | 10554638335 => 5
  | 11811160063 => 43
  | 14138871295 => 5
  | 14452628893 => 67
  | 14512627711 => 17
  | 16173203455 => 5
  | 17179820023 => 29
  | 17179869175 => 5
  | 19440948031 => 967
  | 19954863103 => 7
  | 20944352695 => 5
  | 22238154751 => 40849
  | 22330474495 => 5
  | 23622320095 => 5
  | 26731303543 => 7
  | 27437936407 => 7
  | 29025252511 => 19
  | 29913645055 => 5
  | 30577462783 => 7
  | 30656822935 => 5
  | 30704398303 => 12289
  | 30704402431 => 257
  | 32480690131 => 84431
  | 34359738367 => 31
  | 37727163055 => 5
  | _ => 3

private def cell (p : ℕ) : Bool :=
  if 9511451597 ≤ p ∧ p ≤ 38045806384 ∧ p ≠ 16240345087 ∧ p ≠ 27437936767 then
    let d := witness p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 10).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 36) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hd : d ∈ multipliers)
    (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hLo : 9511451597 ≤ p) (hHi : p ≤ 38045806384) :
    p = 16240345087 ∨ p = 27437936767 := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have hCap : p + 1 ≤ 38045806385 := Nat.succ_le_succ hHi
  have ha36 : a < 36 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 36 ≤ 38045806385)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hb10 : b < 10 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hB : 2 * 11 ^ b ≤ p + 1 :=
      (Nat.mul_le_mul_right (11 ^ b) hTwo).trans
        (hform ▸ Nat.le_mul_of_pos_right (2 ^ a * 11 ^ b) hdPos)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 10 ≤ 38045806385)
      ((Nat.mul_le_mul_left 2 hPow).trans (hB.trans hCap))
  have hrow := checked ⟨a, ha36⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb10)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  obtain ⟨h₁, h₂⟩ := not_or.mp hbad
  have hcond : 9511451597 ≤ p ∧ p ≤ 38045806384 ∧ p ≠ 16240345087 ∧ p ≠ 27437936767 :=
    ⟨hLo, hHi, h₁, h₂⟩
  have hD : 2 ≤ witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

/-- The only two exterior simple primes in this interval with successor factors
in the 33-prime core apart from 2 and 11. -/
theorem interval_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreThroughTwelfth ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreThroughTwelfth)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreThroughTwelfth)
    (hLo : 9511451597 ≤ p) (hHi : p ≤ 38045806384) :
    p = 16240345087 ∨ p = 27437936767 := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ := successor_shape hP E hm4 he4 hC hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers :=
    multipliers_cover hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_succ hHi))
  exact interval_cases (hP p hp).1 ha hD hEq hLo hHi

end OMA.Erdos1052Z11SupportedSieveAfterCore33
