import Erdos1052Z11Source127Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Assigned1783And1933

open private supported_dvd from Erdos1052Z11Source127Without1783

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

private def envelope : ℕ := 2 ^ 11 * 11 ^ 3

private def upper : ℕ → ℕ
  | 1783 => 64
  | 1933 => 1933
  | _ => 0

private def witness1783 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 17
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 19
  | 32 => 3
  | 44 => 3
  | _ => 0

private def witness1933 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 17
  | 32 => 3
  | 44 => 3
  | 64 => 11
  | 88 => 7
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 41
  | 484 => 331
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 19
  | 1331 => 3
  | 1408 => 43
  | _ => 0

private def checked (c k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ envelope then
    let p := (2 * c) * k - 1
    let d := if c = 1783 then witness1783 k else witness1933 k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem rows1783 : (List.range (upper 1783)).all (checked 1783) = true := by decide +kernel

private theorem rows1933 : (List.range (upper 1933)).all (checked 1933) = true := by decide +kernel

private theorem bound {p c : ℕ} (hP : p.Prime) (hp2 : p ≠ 2)
    (hc : c = 1783 ∨ c = 1933) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) :
    (2 * c) * upper c - 1 ≤ p := by
  by_contra! hlt
  have hodd := Nat.odd_iff.mp (hP.odd_of_ne_two hp2)
  have h2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hcp : Nat.Coprime 2 c := by rcases hc with rfl | rfl <;> decide
  obtain ⟨k, hk⟩ := hcp.mul_dvd_of_dvd_of_dvd h2 hd
  have hK : 0 < k ∧ k < upper c := by
    rcases hc with rfl | rfl <;> norm_num [upper] at hlt hk ⊢ <;> omega
  have hcBig : upper c ≤ c := by rcases hc with rfl | rfl <;> decide
  have hcLimit : upper c ≤ 1933 := by rcases hc with rfl | rfl <;> decide
  have hkD : k ∣ envelope := by
    refine supported_dvd hK.1 (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqLe := Nat.le_of_dvd hK.1 hqk
    have hqd := hqk.trans (show k ∣ p + 1 from ⟨2 * c, hk.trans (Nat.mul_comm (2 * c) k)⟩)
    have hqGe := hmin q hq hq2 (by simpa using hq11) hqd
    omega
  have hrows : (List.range (upper c)).all (checked c) = true := by
    rcases hc with rfl | rfl
    · exact rows1783
    · exact rows1933
  have hrow := List.all_eq_true.mp hrows k (List.mem_range.mpr hK.2)
  have heq : (2 * c) * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hcond := And.intro hK.1 hkD
  have hfactor := of_decide_eq_true (by simpa only [checked, if_pos hcond, heq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hP

/-- An assigned source of 1783 is at least 228223. -/
theorem assigned_source1783_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1783 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1783 ≤ q) :
    228223 ≤ p :=
  bound hp hp2 (Or.inl rfl) hd hmin

/-- An assigned source of 1933 is at least 7472977. -/
theorem assigned_source1933_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1933 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1933 ≤ q) :
    7472977 ≤ p :=
  bound hp hp2 (Or.inr rfl) hd hmin

end OMA.Erdos1052Z11Assigned1783And1933
