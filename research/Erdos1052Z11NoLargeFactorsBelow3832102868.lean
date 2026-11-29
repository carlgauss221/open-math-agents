import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NoLargeFactorsBelow3832102868

private def targets : Finset ℕ := {738197503, 907039141, 959512447, 1289301463}

private def witness (c k : ℕ) : ℕ :=
  if k = 2 then 3 else
    match c with
    | 907039141 => 43
    | 959512447 => 3593
    | _ => 5

private theorem checked : ∀ c ∈ targets, Nat.Coprime 2 c ∧ 738197503 ≤ c ∧
    ∀ k ∈ ({1, 2} : Finset ℕ),
      let p := 2 * c * k - 1
      let d := witness c k
      p ≤ 3832102867 → d ∣ p ∧ 2 ≤ d ∧ d < p := by
  decide +kernel

/-- None of the four large core primes supplies an odd prime at most 3832102867. -/
theorem not_dvd_succ {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hHi : p ≤ 3832102867)
    (hc : c ∈ ({738197503, 907039141, 959512447, 1289301463} : Finset ℕ)) :
    ¬ c ∣ p + 1 := by
  intro hd
  obtain ⟨hcop, hcLo, hcert⟩ := checked c hc
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hd
  have hkPos : 0 < k := by
    by_contra! h
    have hkZero : k = 0 := by omega
    simp [hkZero] at hk
  have hCut : 3832102868 < 2 * c * 3 :=
    (by decide : 3832102868 < 2 * 738197503 * 3).trans_le
      (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 2 hcLo))
  have hkLt : k < 3 := by
    by_contra! h
    have hprod := Nat.mul_le_mul_left (2 * c) h
    rw [← hk] at hprod
    exact (not_le_of_gt hCut) (hprod.trans (Nat.succ_le_succ hHi))
  have hkMem : k ∈ ({1, 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have heq : 2 * c * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  obtain ⟨hDiv, hLo, hLt⟩ := hcert k hkMem (heq.symm ▸ hHi)
  rw [heq] at hDiv hLt
  exact Nat.not_prime_of_dvd_of_lt hDiv hLo hLt hp

end OMA.Erdos1052Z11NoLargeFactorsBelow3832102868
