import Erdos1052Z11Branch223Support

namespace OMA.Erdos1052Z11Source43After223

open scoped BigOperators
open OMA.Erdos1052Z11Branch223Sieve
  (branchCore branch223_cutoffs_of_balance successorEnvelope successor_dvd_envelope_of_supported)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def witness : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 31
  | 32 => 3
  | 44 => 3
  | 88 => 7
  | 121 => 5
  | 127 => 67
  | 128 => 3
  | 176 => 3
  | 223 => 127
  | 241 => 5
  | 242 => 3
  | 254 => 3
  | 256 => 5
  | _ => 0

private def validCell (k : ℕ) : Bool :=
  let p := 86 * k - 1
  let d := witness k
  if k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧ 2 ≤ p ∧ p ≠ 5503 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_cells : (List.range 352).all validCell = true := by decide +kernel

private theorem sieve {p k : ℕ} (hp : p.Prime) (h : p + 1 = 86 * k) (hk : k < 352)
    (hd : k ∣ successorEnvelope) (hn : ¬ 43 ∣ k) : p = 5503 := by
  by_contra hne
  have he : 86 * k - 1 = p := by omega
  have hc := List.all_eq_true.mp verified_cells k (List.mem_range.mpr hk)
  have hcond : k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧
      2 ≤ 86 * k - 1 ∧ 86 * k - 1 ≠ 5503 := ⟨hd, hn, he.symm ▸ hp.two_le, he.symm ▸ hne⟩
  have hw := of_decide_eq_true (by simpa only [validCell, if_pos hcond] using hc)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 (he.symm ▸ hp)

private theorem sixty_one_dvd_eleven_pow_add_one {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- In the branch with 223 present, a simple source of 43 is 5503 or at least 30271. -/
theorem source43_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 43 ∣ p + 1) : p = 5503 ∨ 30271 ≤ p := by
  by_cases hlarge : 30271 ≤ p
  · exact Or.inr hlarge
  left
  have hpc : p ∉ branchCore := by
    intro h
    simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, F7, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61P := F7 61 (by decide) (by decide) (by decide) h61d
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd86 : 86 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 43) hd2 hd
  obtain ⟨k, hk⟩ := hd86
  have hkpos : 0 < k := by omega
  have hsmall : k < 352 := by omega
  have h43k : ¬ 43 ∣ k := by
    rintro ⟨a, ha⟩
    exact F6 43 (by decide) (by decide) (by decide) p hp ⟨2 * a, by omega⟩
  refine sieve (hP p hp).1 hk hsmall ?_ h43k
  refine successor_dvd_envelope_of_supported hkpos (by omega) ?_
  intro q hq hqk
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq11 : q = 11
  · exact Or.inr (Or.inl hq11)
  have hqd := hqk.trans (show k ∣ p + 1 from ⟨86, by omega⟩)
  have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
  have hqC : q ∈ branchCore := by
    by_contra hne
    have hlo := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hne
    have := Nat.le_of_dvd hkpos hqk
    omega
  have hs : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
      q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hpc (h3src p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
  · exact (h5no p hp hqd).elim
  · exact (hpc (F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd
      (by decide) ▸ (by decide : 223 ∈ branchCore))).elim
  · exact (hpc (F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hqd
      (by decide) ▸ (by decide : 61 ∈ branchCore))).elim
  · decide
  · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
  · decide
  · decide
  · decide
  · decide

end OMA.Erdos1052Z11Source43After223
