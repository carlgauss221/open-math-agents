import Erdos1052Z11Branch223Support
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NextAssignedSource8191

open private small_supported_dvd from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private def envelope : ℕ := 2 ^ 10 * 11 ^ 3

private def witnesses : List (ℕ × ℕ) := [
  (32, 3),
  (44, 3),
  (88, 5),
  (121, 397),
  (128, 3),
  (176, 3),
  (242, 3),
  (256, 7)]

private def witness (k : ℕ) : ℕ :=
  ((witnesses.find? (fun row => row.1 == k)).map Prod.snd).getD 0

private def goodCell (k : ℕ) : Bool :=
  if k < 352 ∧ k ∣ envelope ∧ 493567 ≤ 16382 * k - 1 ∧ k ≠ 64 then
    let p := 16382 * k - 1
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
    (heq : p + 1 = 16382 * k) (hd : k ∣ envelope)
    (hlo : 493567 ≤ p) : p = 1048447 := by
  by_contra hne
  have r : 16382 * k - 1 = p := by simp only [← heq, Nat.add_sub_cancel]
  have h64 : k ≠ 64 := by
    rintro rfl
    exact hne r.symm
  have hcond : k < 352 ∧ k ∣ envelope ∧ 493567 ≤ 16382 * k - 1 ∧ k ≠ 64 := ⟨hk, hd, r.symm ▸ hlo, h64⟩
  have hcheck := checkedCell hk
  simp only [goodCell, if_pos hcond] at hcheck
  rw [r] at hcheck
  have hd' : 1 < witness k ∧ witness k < p ∧ witness k ∣ p := of_decide_eq_true hcheck
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 hp

/-- If 8191 is the smallest odd prime other than 11 in the successor, a
source at least 493567 is 1048447 or is at least 5766463. -/
theorem source_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hge : 493567 ≤ p)
    (hd : 8191 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 8191 ≤ q) :
    p = 1048447 ∨ 5766463 ≤ p := by
  by_cases hlo : p < 5766463
  · obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 8191) (two_dvd_succ (hp.odd_of_ne_two hp2)) hd
    change p + 1 = 16382 * k at hk
    have hklo : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
    have hkhi : k < 352 := by
      by_contra! h
      have hh : 5766464 ≤ 16382 * k := Nat.mul_le_mul_left 16382 h
      rw [← hk] at hh
      exact (by decide : ¬ 5766464 ≤ 5766463) (hh.trans (Nat.succ_le_of_lt hlo))
    have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
    have henv : k ∣ envelope := by
      refine small_supported_dvd hklo (hkhi.trans (by decide)) (by decide) (by decide) (by decide) ?_
      intro q hq hqk
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      by_cases hq11 : q = 11
      · exact Or.inr (Or.inl hq11)
      have hh := hmin q hq hq2 hq11 (hqk.trans hdk)
      exact ((not_le_of_gt hkhi) ((by decide : 352 ≤ 8191).trans
        (hh.trans (Nat.le_of_dvd hklo hqk)))).elim
    exact Or.inl (checked_source hp hkhi hk henv hge)
  · exact Or.inr (Nat.le_of_not_gt hlo)

end OMA.Erdos1052Z11NextAssignedSource8191
