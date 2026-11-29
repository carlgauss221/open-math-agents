import Erdos1052Z11At166237Bounds

namespace OMA.Erdos1052Z11SmallSourceCutoffs

open OMA.Erdos1052Z11At166237Bounds (twice_dvd)

set_option maxRecDepth 8192

-- Proper divisors for the excluded cofactors, indexed by the scale 2q and k.
private def witness : ℕ → ℕ → ℕ
  | 1352294, 2 => 3
  | 1352294, 3 => 389
  | 1352294, 4 => 5
  | 1352294, 5 => 3
  | 1352294, 6 => 7
  | 1352294, 7 => 179
  | 1352294, 8 => 3
  | 1352294, 9 => 5
  | 1352294, 10 => 17
  | 1352294, 11 => 3
  | 2704586, 1 => 5
  | 2704586, 2 => 3
  | 2704586, 3 => 1213
  | 468422, 2 => 3
  | 468422, 3 => 5
  | 468422, 5 => 3
  | 468422, 6 => 23
  | 468422, 7 => 409
  | 468422, 8 => 3
  | 468422, 9 => 313
  | 468422, 10 => 607
  | 468422, 11 => 3
  | 468422, 12 => 7
  | 468422, 13 => 5
  | 468422, 14 => 3
  | 468422, 15 => 43
  | 468422, 16 => 11
  | 468422, 17 => 3
  | 468422, 18 => 5
  | 468422, 19 => 7
  | 468422, 20 => 3
  | 468422, 21 => 1301
  | _, _ => 0

private def cell (scale : ℕ) (exceptions : List ℕ) (k : ℕ) : Bool :=
  let p := scale * k - 1
  let d := witness scale k
  if 0 < k ∧ k ∉ exceptions then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private theorem checked676147 : (List.range 12).all (cell 1352294 [1]) = true := by decide +kernel
private theorem checked1352293 : (List.range 4).all (cell 2704586 []) = true := by decide +kernel
private theorem checked234211 : (List.range 22).all (cell 468422 [1, 4]) = true := by decide +kernel

private theorem cofactor_mem {scale n p k : ℕ} {exceptions : List ℕ}
    (certificate : (List.range n).all (cell scale exceptions) = true)
    (hp : p.Prime) (heq : p + 1 = scale * k) (hk : k < n) : k ∈ exceptions := by
  by_contra hne
  have hk0 : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    simp [hzero] at heq
  have hpeq : scale * k - 1 = p := by rw [← heq, Nat.add_sub_cancel]
  have hcell := List.all_eq_true.mp certificate k (List.mem_range.mpr hk)
  have hfactor : 1 < witness scale k ∧ witness scale k < p ∧ witness scale k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (And.intro hk0 hne), hpeq] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hp

theorem source676147_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 676147 ∣ p + 1) :
    p = 1352293 ∨ 16227527 ≤ p := by
  by_cases hlarge : 16227527 ≤ p
  · exact Or.inr hlarge
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  have heq : p + 1 = 1352294 * k := hk
  have hs := cofactor_mem checked676147 hp heq (by omega)
  have hk1 : k = 1 := by simpa using hs
  exact Or.inl (by omega)

theorem source1352293_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 1352293 ∣ p + 1) :
    10818343 ≤ p := by
  by_contra! hlarge
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  have heq : p + 1 = 2704586 * k := hk
  have hs := cofactor_mem checked1352293 hp heq (by omega)
  exact List.not_mem_nil hs

theorem source234211_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 234211 ∣ p + 1) :
    p = 468421 ∨ p = 1873687 ∨ 10305283 ≤ p := by
  by_cases hlarge : 10305283 ≤ p
  · exact Or.inr (Or.inr hlarge)
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  have heq : p + 1 = 468422 * k := hk
  have hs := cofactor_mem checked234211 hp heq (by omega)
  have hcases : k = 1 ∨ k = 4 := by simpa using hs
  rcases hcases with h1 | h4
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))

end OMA.Erdos1052Z11SmallSourceCutoffs
