import Erdos1052H2Z41Requires1303

namespace OMA.Erdos1052Z41Source1303

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 41))
    (hN2 : N + 1 ≤ c * (2 * 41 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 41) - 1).Prime → c * (2 ^ i * 41) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1 := by
  intro i j hp
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs0 i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i < i1
    · exact Or.inl (hs1 i hi hp)
    · right
      have hpow : 2 ^ i1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 41 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 41 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 41 ≤ (41 : ℕ) ^ j := Nat.le_self_pow hj0 41
    have hbig : 3 * 3 ≤ c * 41 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (41 : ℕ) ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

/-- The least odd prime divisor in the non-pure cofactor gives a lower
bound for a kept parent. -/
private theorem kept_parent_form_above {p c z N : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1) (hpodd : p % 2 = 1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ c → r ∣ p + 1 → N ≤ r) :
    (∃ i j : ℕ, p + 1 = c * (2 ^ i * z ^ j)) ∨ 2 * c * N ≤ p + 1 := by
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = z
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    exact Or.inl ⟨i, j, hM.trans (congrArg (fun x => c * x) hij)⟩
  · right
    push Not at hall
    obtain ⟨r, hprime, h2, hdiv, hz⟩ := hall
    have hpdiv : r ∣ p + 1 := by
      rw [hM]
      exact Dvd.dvd.mul_left hdiv c
    have hrc : r ≠ c := by
      rintro rfl
      exact hsq (by rw [hM]; exact mul_dvd_mul_left r hdiv)
    have hMeven : 2 ∣ M := by
      have hcodd := hc.eq_two_or_odd.resolve_left hc2
      have hprod : (c * M) % 2 = 0 := by rw [← hM]; omega
      rw [Nat.mul_mod, hcodd] at hprod
      simp only [one_mul, Nat.mod_mod] at hprod
      exact Nat.dvd_of_mod_eq_zero hprod
    have h2r : 2 * r ∣ M :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hprime).mpr h2.symm)
        hMeven hdiv
    calc
      2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (hr r hprime h2 hz hrc hpdiv)
      _ = c * (2 * r) := by ring
      _ ≤ c * M := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r)
      _ = p + 1 := hM.symm

private theorem power_eq_one_of_mod {q a d : ℕ}
    (h : a ^ d % q = 1 % q) : (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem no_root {a i t : ℕ} (ht : Odd t) (h : (a : ZMod 1303) ^ t = 1) : ¬ 1303 ∣ a ^ i + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (a ^ i + 1) 1303).mpr hd
  push_cast at hz
  have hn : (a : ZMod 1303) ^ i = -1 := eq_neg_of_add_eq_zero_left hz
  have he : ((a : ZMod 1303) ^ i) ^ t = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
  rw [hn, ht.neg_pow, one_pow] at he
  exact (by decide : (-1 : ZMod 1303) ≠ 1) he

private theorem forms1303 : ∀ i j : ℕ, (1303 * (2 ^ i * 41 ^ j) - 1).Prime →
    1303 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      166783 ≤ 1303 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem source_with_13 {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (hd : 1303 ∣ p + 1) (h13 : 13 ∣ p + 1) : p = 135511 ∨ 166783 ≤ p := by
  by_cases hs : 166783 ≤ p
  · exact Or.inr hs
  have heven : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by clear * - ho; omega)
  have hcop : Nat.Coprime 1303 13 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
  have hc2 : Nat.Coprime 2 (1303 * 13) := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
  have hprod : 33878 ∣ p + 1 := hc2.mul_dvd_of_dvd_of_dvd heven (hcop.mul_dvd_of_dvd_of_dvd hd h13)
  obtain ⟨k, hk⟩ := hprod
  have hcases : p = 33877 ∨ p = 67755 ∨ p = 101633 ∨ p = 135511 := by
    clear * - hk hs
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact Or.inl rfl

set_option exponentiation.threshold 6144 in
/-- 1303 is supplied by a simple prime, with 135511 as the only small possibility. -/
theorem source_of_1303 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) :
    ∃ p ∈ P, 1303 ∣ p + 1 ∧ (p = 135511 ∨ 166783 ≤ p) ∧ (2131 ∈ P → 166783 ≤ p) := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hqPr := (hP 1303 h1303).1
  have hOdd : Odd (651 : ℕ) := ⟨325, by norm_num⟩
  have hn2 : ¬ 1303 ∣ 2 ^ m + 1 := no_root hOdd (power_eq_one_of_mod (by decide))
  have hnz : ¬ 1303 ∣ 1 + 41 ^ e := by
    rw [Nat.add_comm]
    exact no_root hOdd (power_eq_one_of_mod (by decide))
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h1303).mul_left (2 ^ (m + 1) * 41 ^ e)
  rw [← E] at hprod
  have hprod := (hqPr.dvd_mul.mp hprod).resolve_left (fun h =>
    (hqPr.dvd_mul.mp h).elim (fun d => hn2 d) (fun d => hnz d))
  obtain ⟨p, hp, hp1303⟩ := (Prime.dvd_finsetProd_iff hqPr.prime _).mp hprod
  have hpp := (hP p hp).1
  have ho := hpp.eq_two_or_odd.resolve_left (hP p hp).2
  have hbig := Nat.le_of_dvd (Nat.succ_pos p) hp1303
  have hshape : p = 135511 ∨ 166783 ≤ p := by
    by_cases hd13 : 13 ∣ p + 1
    · exact source_with_13 hpp ho hp1303 hd13
    have hl (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hr1303 : r ≠ 1303)
        (hrd : r ∣ p + 1) : 127 ≤ r := by
      by_contra! hlt
      have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
      have hrS : r ∈ S := by
        by_contra hrout
        have hLarge := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap r hrP hrout
        have hSmall : r ≤ 1285 := by clear * - hlt; omega
        exact (not_lt_of_ge hSmall) hLarge
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
      rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := h3src p hp hrd
        rw [h] at hbig
        exact (by decide : ¬ 1303 ≤ 5 + 1) hbig
      · exact h5no p hp hrd
      · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
        rw [h] at hbig
        exact (by decide : ¬ 1303 ≤ 13 + 1) hbig
      · exact hd13 hrd
      · exact (Nat.lt_irrefl 127) hlt
      · exact (by decide : ¬ (163 : ℕ) < 127) hlt
      · exact hr1303 rfl
    rcases kept_parent_form_above (N := 127) hqPr (by decide) hp1303
        (F6 1303 hqPr (by decide) (by decide) p hp) ho hl with ⟨i, j, heq⟩ | hfar
    · have hpEq : p = 1303 * (2 ^ i * 41 ^ j) - 1 := by rw [← heq, Nat.add_sub_cancel]
      right
      rw [hpEq]
      exact (forms1303 i j (hpEq ▸ hpp)).resolve_left (by simp)
    · right
      clear * - hfar
      omega
  refine ⟨p, hp, hp1303, hshape, fun h2131 => ?_⟩
  rcases hshape with rfl | hfar
  · have h := F3 13 (by norm_num) (by decide) (by decide) 135511 hp 2131 h2131 (by decide) (by decide)
    exact ((by decide : (135511 : ℕ) ≠ 2131) h).elim
  · exact hfar

end OMA.Erdos1052Z41Source1303

