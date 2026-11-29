import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

namespace OMA.Erdos1052Z11PureSuccessorsTo29

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

/-- The candidates for a pure successor in the bounded seventh-prime window. -/
def pureCandidatesTo29 : Finset ℕ :=
  {1578820696192615785848373247, 4104317083266350802664423423, 4182980144379515772210249727,
    6436321063628285726135681023, 10874114398767842759398129663, 28268449735859372485857247231,
    31038897942201777945149702143}

private def extraDivisor : ℕ → ℕ
  | 1260765782503374220123115647 => 31
  | 1410858997372808088415895551 => 1303
  | 1437899424630458546697273343 => 1237
  | 1766778108491210780366077951 => 47
  | 1977111708866880501708750847 => 23
  | 2212485365622223218359140351 => 16101780848479
  | 2383635307545441884920265521 => 89
  | 2475880078570760549798248447 => 127
  | 2667405291907965292161302527 => 104796514873
  | 2984957878739164220119580671 => 23
  | 3340314861366195381629616127 => 41
  | 3737976824576445948543107071 => 1186860319
  | 4680960773547844164462313471 => 29479631911
  | 5139718133792613179246772223 => 5083579
  | 6934211803768558210677136063 => 19
  | 8683513829059386822166052863 => 43
  | 9534541230181767539681062087 => 17
  | 10669621167631861168645210111 => 47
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
  | _ => 1

private def divisor (p : ℕ) : ℕ :=
  if 3 ∣ p then 3 else if 5 ∣ p then 5 else if 7 ∣ p then 7 else extraDivisor p

private def cell (p : ℕ) : Bool :=
  if 1200000000000000000000000000 ≤ p ∧ p < 100000000000000000000000000000 ∧ p ∉ pureCandidatesTo29 then
    let d := divisor p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a j : ℕ) : Bool :=
  if 0 < a then cell (2 ^ a * 11 ^ j - 1) else true

private theorem checked : ∀ (a : Fin 97) (j : Fin 28), row a j = true := by
  decide +kernel

theorem pure_candidates_to29_count : pureCandidatesTo29.card = 7 := by
  decide +kernel

/-- A prime in the tested interval with successor of the pure form belongs to the list. -/
theorem pure_candidate_to29 {p : ℕ} (hPrime : p.Prime)
    (hLo : 1200000000000000000000000000 ≤ p) (hHi : p < 100000000000000000000000000000)
    (hShape : ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) : p ∈ pureCandidatesTo29 := by
  obtain ⟨a, j, hEq⟩ := hShape
  have ha : 0 < a := by
    by_contra! h
    have haZero : a = 0 := by omega
    have hpOdd := hPrime.eq_two_or_odd.resolve_left
      (ne_of_gt ((by decide : 2 < 1200000000000000000000000000).trans_le hLo))
    have hOdd := Nat.odd_iff.mp ((show Odd (11 : ℕ) by decide).pow (n := j))
    rw [haZero, pow_zero, one_mul] at hEq
    rw [← hEq] at hOdd
    omega
  have hCap : p + 1 ≤ 100000000000000000000000000000 := Nat.succ_le_of_lt hHi
  have ha97 : a < 97 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 :=
      hEq ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    exact (by decide : ¬ 2 ^ 97 ≤ (100000000000000000000000000000 : ℕ)) (hPow.trans (hA.trans hCap))
  have hj28 : j < 28 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hJ : 2 * 11 ^ j ≤ p + 1 := hEq ▸ Nat.mul_le_mul_right (11 ^ j) hTwo
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide : ¬ 2 * 11 ^ 28 ≤ (100000000000000000000000000000 : ℕ))
      ((Nat.mul_le_mul_left 2 hPow).trans (hJ.trans hCap))
  have hRow := checked ⟨a, ha97⟩ ⟨j, hj28⟩
  change row a j = true at hRow
  simp only [row, if_pos ha] at hRow
  rw [← hEq, Nat.add_sub_cancel] at hRow
  by_contra hOut
  have hCell : 1200000000000000000000000000 ≤ p ∧ p < 100000000000000000000000000000 ∧
      p ∉ pureCandidatesTo29 := ⟨hLo, hHi, hOut⟩
  have hDiv : 2 ≤ divisor p ∧ divisor p < p ∧ divisor p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hCell] using hRow)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hPrime

end OMA.Erdos1052Z11PureSuccessorsTo29
