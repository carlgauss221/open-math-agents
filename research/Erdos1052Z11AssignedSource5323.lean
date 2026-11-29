import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AssignedSource5323

open private small_supported_dvd from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3

private def witnesses : List (ℕ × ℕ) := [
  (1, 5),
  (2, 3),
  (4, 97),
  (8, 3),
  (11, 3),
  (16, 5),
  (32, 3),
  (44, 3),
  (64, 13),
  (88, 271),
  (121, 5),
  (128, 3),
  (176, 3),
  (242, 3),
  (256, 5)]

private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 352 ∧ k ∣ envelope ∧ k ≠ 22 then
    let p := 10646 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def block (j : ℕ) : Bool := (List.range 256).all (fun k => goodCell (256 * j + k))

private theorem block0 : block 0 = true := by decide +kernel
private theorem block1 : block 1 = true := by decide +kernel
private theorem checkedCell {k : ℕ} (hk : k < 352) : goodCell k = true := by
  have cases : k / 256 = 0 ∨ k / 256 = 1 := by omega
  have step {j : ℕ} (hj : block j = true) (h : k / 256 = j) : goodCell k = true := by
    have hmod : k % 256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hvalue := List.all_eq_true.mp hj (k % 256) hmod
    have hk' : 256 * j + k % 256 = k := by rw [← h]; exact Nat.div_add_mod _ _
    simpa only [hk'] using hvalue
  rcases cases with h | h
  · exact step block0 h
  · exact step block1 h

private theorem checked_source {p k : ℕ} (hp : p.Prime) (hk : k < 352)
    (heq : p + 1 = 10646 * k) (hd : k ∣ envelope) : p = 234211 := by
  by_contra hne
  have r : 10646 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h22 : k ≠ 22 := by
    rintro rfl
    exact hne r.symm
  have hcond : k < 352 ∧ k ∣ envelope ∧ k ≠ 22 := ⟨hk, hd, h22⟩
  have hcheck := checkedCell hk
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, r] using hcheck)
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

/-- The only source below 3747391 whose smallest odd prime other than 11
is 5323 is the prime 234211. -/
theorem source_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 5323 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 5323 ≤ q) :
    p = 234211 ∨ 3747391 ≤ p := by
  by_cases hlo : p < 3747391
  · obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 5323) (two_dvd_succ (hp.odd_of_ne_two hp2)) hd
    change p + 1 = 10646 * k at hk
    have hklo : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    have hkhi : k < 352 := by
      by_contra! h
      have hh : 3747392 ≤ 10646 * k := Nat.mul_le_mul_left 10646 h
      rw [← hk] at hh
      exact (by decide : ¬ 3747392 ≤ 3747391) (hh.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have henv : k ∣ envelope := by
      refine small_supported_dvd hklo (hkhi.trans (by decide)) (by decide) (by decide) (by decide) ?_
      intro q hq hqk
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      by_cases hq11 : q = 11
      · exact Or.inr (Or.inl hq11)
      have hh := hmin q hq hq2 hq11 (hqk.trans hdk)
      exact ((not_le_of_gt hkhi) ((by decide : 352 ≤ 5323).trans
        (hh.trans (Nat.le_of_dvd hklo hqk)))).elim
    exact Or.inl (checked_source hp hkhi hk henv)
  · exact Or.inr (Nat.le_of_not_gt hlo)

end OMA.Erdos1052Z11AssignedSource5323
