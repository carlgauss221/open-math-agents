import Erdos1052H2Z23CloseCore9087613927423

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- With 9087613927423 excluded, the least prime outside the preceding core
is at least 18174082678783. -/
theorem extra_prime_ge_18174082678783_of_1168953960703 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith1168953960703 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWith1168953960703) : 18174082678783 ≤ p := by
  obtain ⟨q, _, _, hCases, hMin⟩ := least_additional_prime_three_cases_of_1168953960703
    hP E hm he heEven hCore
  have hq : 18174082678783 ≤ q := by omega
  exact hq.trans (hMin p hp hout)

private def cofactor (a : Fin 5) : ℕ := ![1, 1685503, 16777183, 138657247, 797372287] a

-- Proper divisors for every excluded source in the interval.
private def divisor (i j a : ℕ) : ℕ :=
  match i, j, a with
  | 0, 1, 3 => 2
  | 0, 1, 4 => 2
  | 0, 2, 2 => 2
  | 0, 3, 1 => 2
  | 0, 7, 0 => 2
  | 1, 0, 4 => 11
  | 1, 1, 3 => 3
  | 1, 2, 1 => 7
  | 1, 2, 2 => 4947779
  | 1, 7, 0 => 3
  | 2, 0, 4 => 3
  | 2, 1, 2 => 281
  | 2, 1, 3 => 7
  | 2, 2, 1 => 3
  | 2, 7, 0 => 5
  | 3, 0, 3 => 7
  | 3, 0, 4 => 43
  | 3, 1, 2 => 3
  | 3, 1, 3 => 3
  | 3, 2, 1 => 31
  | 3, 6, 0 => 7
  | 4, 0, 3 => 3
  | 4, 0, 4 => 3
  | 4, 2, 1 => 3
  | 4, 6, 0 => 3
  | 5, 0, 3 => 43
  | 5, 1, 1 => 3
  | 5, 1, 2 => 3
  | 5, 6, 0 => 5
  | 6, 0, 2 => 3
  | 6, 0, 3 => 3
  | 6, 1, 1 => 157
  | 6, 1, 2 => 43
  | 6, 6, 0 => 3
  | 7, 0, 2 => 47
  | 7, 0, 3 => 29
  | 7, 1, 1 => 3
  | 7, 6, 0 => 31
  | 8, 0, 2 => 3
  | 8, 1, 1 => 7
  | 8, 5, 0 => 5
  | 9, 0, 2 => 5870857
  | 9, 1, 1 => 3
  | 9, 5, 0 => 3
  | 10, 0, 1 => 3
  | 10, 0, 2 => 3
  | 10, 5, 0 => 7
  | 11, 0, 1 => 89
  | 11, 5, 0 => 3
  | 12, 0, 1 => 3
  | 12, 4, 0 => 3
  | 13, 0, 1 => 23
  | 13, 4, 0 => 31
  | 14, 4, 0 => 3
  | 15, 4, 0 => 5
  | 16, 4, 0 => 3
  | 17, 3, 0 => 3
  | 18, 3, 0 => 5
  | 19, 3, 0 => 3
  | 20, 3, 0 => 19
  | 21, 2, 0 => 5
  | 22, 2, 0 => 3
  | 23, 2, 0 => 239
  | 24, 2, 0 => 3
  | 25, 2, 0 => 5
  | 26, 1, 0 => 7
  | 27, 1, 0 => 3
  | 28, 1, 0 => 5
  | 29, 1, 0 => 3
  | 30, 0, 0 => 3
  | 30, 1, 0 => 17
  | 31, 0, 0 => 5
  | 32, 0, 0 => 3
  | 33, 0, 0 => 7
  | 34, 0, 0 => 3
  | _, _, _ => 0

private def verified (i : Fin 35) (j : Fin 8) (a : Fin 5) : Bool :=
  let p := 16927 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor a) - 1
  let d := divisor i j a
  if 18174082678783 ≤ p ∧ p < 431907862465567 ∧ p ≠ 104507354603887 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 35) :
    (List.finRange 8).all (fun j => (List.finRange 5).all (verified i j)) = true := by
  fin_cases i <;> rfl

/-- The only simple source of 16927 below 431907862465567 is 104507354603887,
which also supplies 16777183. This restriction applies to all three remaining minima. -/
theorem supplier_16927_gap_of_1168953960703 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith1168953960703 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 16927 ∣ p + 1) :
    p = 104507354603887 ∨ 431907862465567 ≤ p := by
  by_contra! h
  obtain ⟨hne, hhi⟩ := h
  have hpout : p ∉ coreWith1168953960703 := fun hc =>
    ((by decide : ∀ r ∈ coreWith1168953960703, ¬ 16927 ∣ r + 1) p hc) hd
  have hlo := extra_prime_ge_18174082678783_of_1168953960703 hP E hm he heEven hCore hp hpout
  obtain ⟨t, ht⟩ := hd
  have htPos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htMax : t < 25515913184 := by
    clear * - ht hhi
    omega
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsources : ∀ r ∈ coreWith1168953960703, r < 25515913184 →
      r = 5 ∨ r = 16927 ∨ r = 1685503 ∨ r = 16777183 ∨ r = 138657247 ∨ r = 797372287 ∨
      ∃ q ∈ coreWith1168953960703, r ∣ q + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) :
      r = 23 ∨ ∃ a : Fin 5, a ≠ 0 ∧ r = cofactor a := by
    by_cases hr23 : r = 23
    · exact Or.inl hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrSmall := (Nat.le_of_dvd htPos hrd).trans_lt htMax
    have hrC : r ∈ coreWith1168953960703 := by
      by_contra hrout
      have hle := extra_prime_ge_18174082678783_of_1168953960703 hP E hm he heEven hCore hrP hrout
      clear * - hrSmall hle
      omega
    rcases hsources r hrC hrSmall with rfl | rfl | rfl | rfl | rfl | rfl | ⟨q, hq, hqd⟩
    · exact (h5no p hp hdr).elim
    · have hsquare : (16927 : ℕ) * 16927 ∣ p + 1 := by
        rw [ht]
        exact Nat.mul_dvd_mul_left 16927 hrd
      exact (F6 16927 hr hr2 (by decide) p hp hsquare).elim
    · exact Or.inr ⟨1, by decide, rfl⟩
    · exact Or.inr ⟨2, by decide, rfl⟩
    · exact Or.inr ⟨3, by decide, rfl⟩
    · exact Or.inr ⟨4, by decide, rfl⟩
    · exact (hpout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp q
        (hCore hq) hdr hqd) ▸ hq)).elim
  have hFew : ∃ k l : ℕ, ∃ a : Fin 5, t = 2 ^ k * 23 ^ l * cofactor a := by
    by_cases hFactor : ∃ a : Fin 5, a ≠ 0 ∧ cofactor a ∣ t
    · obtain ⟨a, ha, hdv⟩ := hFactor
      obtain ⟨u, hu⟩ := hdv
      have huPos : u ≠ 0 := by
        intro hu0
        simp only [hu0, Nat.mul_zero] at hu
        exact (Nat.ne_of_gt htPos) hu
      have hPure (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ u) : r = 23 := by
        rcases hOdd r hr hr2 (hu ▸ hrd.mul_left _) with h23 | ⟨b, hb, heq⟩
        · exact h23
        · have hMin := (by decide : ∀ s : Fin 5, s ≠ 0 → 1685503 ≤ cofactor s)
          have hMul := Nat.mul_le_mul (hMin a ha) (hMin b hb)
          have hle := Nat.le_of_dvd htPos (hu ▸ Nat.mul_dvd_mul_left (cofactor a) hrd)
          rw [heq] at hle
          clear * - hMul hle htMax
          omega
      obtain ⟨k, l, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := u) (z := 23) huPos hPure
      exact ⟨k, l, a, by rw [hu, h]; ac_rfl⟩
    · have hPure (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
        rcases hOdd r hr hr2 hrd with h23 | ⟨a, ha, heq⟩
        · exact h23
        · exact (hFactor ⟨a, ha, heq ▸ hrd⟩).elim
      obtain ⟨k, l, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23) (Nat.ne_of_gt htPos) hPure
      exact ⟨k, l, 0, by simpa [cofactor] using h⟩
  obtain ⟨k, l, a, hform⟩ := hFew
  have h2le := Nat.le_of_dvd htPos (hform ▸
    ((dvd_mul_right (2 ^ k) (23 ^ l)).trans (dvd_mul_right _ (cofactor a))))
  have h23le := Nat.le_of_dvd htPos (hform ▸
    ((dvd_mul_left (23 ^ l) (2 ^ k)).trans (dvd_mul_right _ (cofactor a))))
  have hk : k < 35 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le htMax
    omega
  have hl : l < 8 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le htMax
    omega
  let i : Fin 35 := ⟨k, hk⟩
  let j : Fin 8 := ⟨l, hl⟩
  have hcell := List.all_eq_true.mp ((List.all_eq_true.mp (checked_row i)) j (by simp)) a (by simp)
  have hCond : 18174082678783 ≤ p ∧ p < 431907862465567 ∧ p ≠ 104507354603887 := ⟨hlo,hhi,hne⟩
  let d := divisor i j a
  have hDiv : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← hform, ← ht, Nat.add_sub_cancel, if_pos hCond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 (hP p hp).1

/-- The source of 16927 is unique and lies in the verified gap. -/
theorem unique_supplier_of_16927_after_1168953960703 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith1168953960703 ⊆ P) :
    ∃! p, p ∈ P ∧ 16927 ∣ p + 1 ∧ (p = 104507354603887 ∨ 431907862465567 ≤ p) := by
  have hmEven : 2 ∣ m := by
    clear * - hm
    omega
  have h16927 : 16927 ∈ P := hCore (by decide)
  obtain ⟨p, hp, hd⟩ :=
    has_supplier_of_mod_four_three hP E hmEven heEven h16927 (by decide)
  have hGap := supplier_16927_gap_of_1168953960703 hP E hm he heEven hCore hp hd
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hrd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  exact ⟨p, ⟨hp, hd, hGap⟩, fun q hq =>
    F3 16927 (hP _ h16927).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd⟩

/-- With a different source of 16777183, the source of 16927 is at least 431907862465567. -/
theorem supplier_16927_far_of_other_16777183_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith1168953960703 ⊆ P)
    {p q : ℕ} (hp : p ∈ P) (hd : 16927 ∣ p + 1) (hq : q ∈ P) (hqd : 16777183 ∣ q + 1)
    (hne : q ≠ 104507354603887) : 431907862465567 ≤ p := by
  rcases supplier_16927_gap_of_1168953960703 hP E hm he heEven hCore hp hd with rfl | h
  · have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
      fun _ hr hrd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have h16777183 : 16777183 ∈ P := hCore (by decide)
    exact (hne (F3 16777183 (hP _ h16777183).1 (by decide) (by decide)
      q hq 104507354603887 hp hqd (by decide))).elim
  · exact h

end OMA.Erdos1052Z23With16927And524287
