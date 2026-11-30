import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

namespace OMA.Erdos1052Z11PureSuccessorsTo30

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

/-- The pure successor candidates in the bounded eighth-prime window. -/
def pureCandidatesTo30 : Finset ℕ :=
  {28268449735859372485857247231, 31038897942201777945149702143,
    299581489507062026525588062207, 368102252705397387954501976063}

private def extraDivisor : ℕ → ℕ
  | 11939831514956656880478322687 => 17
  | 13361259445464781526518464511 => 719
  | 13617340432139183023890366463 => 229
  | 14951907298305783794172428287 => 17
  | 16731920577518063088840998911 => 31
  | 18723843094191376657849253887 => 17
  | 20172252520053987521969850367 => 8761
  | 22573743957964929414654328831 => 71
  | 25261131139081852573573971967 => 1847
  | 31633787341870088027340013567 => 1567
  | 35399765849955571493746245631 => 23
  | 38869118386806637168053714943 => 6062355144673
  | 39614081257132168796771975167 => 31
  | 48674678043688910803901087743 => 359
  | 52439976765999721468245841483 => 49199
  | 65669073332261612842630774783 => 152921690863
  | 80689010080215950087879401471 => 23
  | 82235490140681810867948355583 => 1892489
  | 90294975831859717658617315327 => 89
  | 101044524556327410294295887871 => 881
  | 102981137018052571618170896383 => 53
  | 113073798943437489943428988927 => 11161
  | 126535149367480352109360054271 => 492911
  | 141599063399822285974984982527 => 367
  | 152552659682908280634896993407 => 18881542997777
  | 158456325028528675187087900671 => 11447
  | 170713938682109778698323361791 => 17
  | 191037304239306510087653163007 => 17231
  | 213780151127436504424295432191 => 17
  | 234731665687900945710194622463 => 43
  | 239230516772892540706758852607 => 89
  | 267710729240289009421455982591 => 17
  | 293947707800225193583406219263 => 5167
  | 496622367075228447122395234303 => 739
  | 610210638731633122539587973631 => 263
  | 621905894188906194688859439103 => 43
  | 682855754728439114793293447167 => 113
  | 764149216957226040350612652031 => 455647
  | 778794848699022572862417403903 => 423949
  | 855120604509746017697181728767 => 7393
  | 956922067091570162827035410431 => 23
  | _ => 1

private def divisor (p : ℕ) : ℕ :=
  if 3 ∣ p then 3 else if 5 ∣ p then 5 else if 7 ∣ p then 7 else extraDivisor p

private def cell (p : ℕ) : Bool :=
  if 11000000000000000000000000000 ≤ p ∧ p < 1000000000000000000000000000000 ∧ p ∉ pureCandidatesTo30 then
    let d := divisor p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a j : ℕ) : Bool :=
  if 0 < a then cell (2 ^ a * 11 ^ j - 1) else true

private theorem checked : ∀ (a : Fin 100) (j : Fin 29), row a j = true := by
  decide +kernel

theorem pure_candidates_to30_count : pureCandidatesTo30.card = 4 := by
  decide +kernel

/-- A prime in the tested interval with successor of the pure form belongs to the list. -/
theorem pure_candidate_to30 {p : ℕ} (hPrime : p.Prime)
    (hLo : 11000000000000000000000000000 ≤ p) (hHi : p < 1000000000000000000000000000000)
    (hShape : ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) : p ∈ pureCandidatesTo30 := by
  obtain ⟨a, j, hEq⟩ := hShape
  have ha : 0 < a := by
    by_contra! h
    have haZero : a = 0 := by omega
    have hpOdd := hPrime.eq_two_or_odd.resolve_left
      (ne_of_gt ((by decide : 2 < 11000000000000000000000000000).trans_le hLo))
    have hOdd := Nat.odd_iff.mp ((show Odd (11 : ℕ) by decide).pow (n := j))
    rw [haZero, pow_zero, one_mul] at hEq
    rw [← hEq] at hOdd
    omega
  have hCap : p + 1 ≤ 1000000000000000000000000000000 := Nat.succ_le_of_lt hHi
  have ha100 : a < 100 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 :=
      hEq ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    exact (by decide : ¬ 2 ^ 100 ≤ (1000000000000000000000000000000 : ℕ)) (hPow.trans (hA.trans hCap))
  have hj29 : j < 29 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hJ : 2 * 11 ^ j ≤ p + 1 := hEq ▸ Nat.mul_le_mul_right (11 ^ j) hTwo
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 29 ≤ (1000000000000000000000000000000 : ℕ))
      ((Nat.mul_le_mul_left 2 hPow).trans (hJ.trans hCap))
  have hRow := checked ⟨a, ha100⟩ ⟨j, hj29⟩
  change row a j = true at hRow
  simp only [row, if_pos ha] at hRow
  rw [← hEq, Nat.add_sub_cancel] at hRow
  by_contra hOut
  have hCell : 11000000000000000000000000000 ≤ p ∧ p < 1000000000000000000000000000000 ∧
      p ∉ pureCandidatesTo30 := ⟨hLo, hHi, hOut⟩
  have hDiv : 2 ≤ divisor p ∧ divisor p < p ∧ divisor p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hCell] using hRow)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hPrime

end OMA.Erdos1052Z11PureSuccessorsTo30
