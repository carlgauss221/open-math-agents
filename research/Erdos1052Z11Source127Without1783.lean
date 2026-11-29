import Erdos1052Z11Branch223Support
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source127Without1783

open scoped BigOperators
open OMA.Erdos1052Z11Branch223Sieve (branchCore branch223_cutoffs_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private witnesses from Erdos1052Z11Branch223Sieve
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one
  from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def successorEnvelope : ℕ := 2 ^ 11 * 11 ^ 3 * 43 * 127 * 223 * 241 * 967

private def cofactorEnvelope : ℕ := 2 ^ 11 * 11 ^ 3 * 43 * 223 * 241 * 967

private def successorExceptions : Finset ℕ := insert 1783 (insert 1933 branchCore)

private def extendedWitnesses : ℕ → ℕ → ℕ
  | 1, 1892 => 31
  | 1, 1928 => 41
  | 1, 1936 => 3
  | 1, 2032 => 3
  | 1, 2048 => 23
  | 1, 2453 => 2
  | 1, 2651 => 2
  | 1, 2662 => 3
  | 254, 1784 => 3
  | 254, 1892 => 3
  | 254, 1928 => 3
  | 254, 1934 => 3
  | 254, 1936 => 7
  | 254, 2048 => 3
  | 254, 2453 => 3
  | 254, 2651 => 3
  | scale, k => witnesses scale k

private def validCell {N : ℕ} (envelope scale : ℕ) (exceptions : Finset ℕ)
    (k : Fin N) : Bool :=
  let p := scale * (k : ℕ) - 1
  if (k : ℕ) ∣ envelope ∧ 2 ≤ p ∧ p ∉ exceptions then
    let d := extendedWitnesses scale k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_successors :
    (List.finRange 2663).all (validCell successorEnvelope 1 successorExceptions) = true :=
  by decide +kernel

private theorem verified_cofactors :
    (List.finRange 2662).all (validCell cofactorEnvelope 254 {240283}) = true :=
  by decide +kernel

private theorem prime_in_exceptions {N envelope scale : ℕ} {exceptions : Finset ℕ} (k : Fin N)
    (certificate : (List.finRange N).all (validCell envelope scale exceptions) = true)
    (hdiv : (k : ℕ) ∣ envelope) (hprime : (scale * (k : ℕ) - 1).Prime) :
    scale * (k : ℕ) - 1 ∈ exceptions := by
  by_contra hne
  have hcell := List.all_eq_true.mp certificate k (by simp)
  have hcond : (k : ℕ) ∣ envelope ∧ 2 ≤ scale * (k : ℕ) - 1 ∧
      scale * (k : ℕ) - 1 ∉ exceptions := ⟨hdiv, hprime.two_le, hne⟩
  have hd := of_decide_eq_true (by simpa only [validCell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hprime

private theorem supported_dvd {x D : ℕ} (hpos : 0 < x) (hlt : x < 2663) (hD : D ≠ 0)
    (hTwo : 2 ^ 11 ∣ D) (hEleven : 11 ^ 3 ∣ D)
    (hSupport : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x →
      q ∣ D ∧ ¬ q * q ∣ x) : x ∣ D := by
  apply (Nat.factorization_le_iff_dvd hpos.ne' hD).mp
  intro q
  by_cases hz : x.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_prime x hn)
  have hd : q ∣ x := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_dvd hn)
  by_cases hq2 : q = 2
  · subst q
    exact (factorization_le_of_lt_power hpos Nat.prime_two (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp hTwo)
  by_cases hq11 : q = 11
  · subst q
    have hPrime11 : Nat.Prime 11 := by decide
    exact (factorization_le_of_lt_power hpos hPrime11 (by omega)).trans
      ((hPrime11.pow_dvd_iff_le_factorization hD).mp hEleven)
  obtain ⟨hDq, hSq⟩ := hSupport q hq hq2 hq11 hd
  have hOne : x.factorization q ≤ 1 := by
    by_contra! hBad
    exact hSq (by simpa only [pow_two] using
      ((hq.pow_dvd_iff_le_factorization hpos.ne').mpr (show 2 ≤ x.factorization q by omega)))
  exact hOne.trans ((hq.dvd_iff_one_le_factorization hD).mp hDq)

private theorem small_prime_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h223 : 223 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ branchCore) (hlt : p < 2662) :
    p = 1783 ∨ p = 1933 := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, F7, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61 := F7 61 (by decide) (by decide) (by decide) h61d
  have hlow := (branch223_cutoffs_of_balance hP hm he h223 E).1
  have hD : p + 1 ∣ successorEnvelope := by
    refine supported_dvd (by omega) (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hd
    obtain ⟨hpPrime, hp2⟩ := hP p hp
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hd
    have hqSmall := two_mul_le hq hq2 hpPrime hp2 hd
    have hqC : q ∈ branchCore := by
      by_contra hqOut
      have := hlow q hqP hqOut
      omega
    refine ⟨?_, F6 q hq hq2 (by simpa using hq11) p hp⟩
    have hqCases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
        q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
    rcases hqCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hout (h3 p hp hd ▸ (by decide : 5 ∈ branchCore))).elim
    · exact (h5 p hp hd).elim
    · exact (hout (F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd
        (by decide) ▸ (by decide : 223 ∈ branchCore))).elim
    · exact (hout (F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd
        (by decide) ▸ (by decide : 61 ∈ branchCore))).elim
    · decide
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    all_goals decide
  let k : Fin 2663 := ⟨p + 1, by omega⟩
  have heq : 1 * (k : ℕ) - 1 = p := by dsimp [k]; omega
  have hmem := prime_in_exceptions k verified_successors hD (heq.symm ▸ (hP p hp).1)
  rw [heq] at hmem
  simpa only [successorExceptions, Finset.mem_insert, hout, or_false] using hmem

/-- A simple source of 127 is either 240283 or at least 676147 in the
223 branch with 1783 absent. -/
theorem source127_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h223 : 223 ∈ P) (h1783 : 1783 ∉ P)
    {p : ℕ} (hp : p ∈ P) (h127 : 127 ∣ p + 1) :
    p = 240283 ∨ 676147 ≤ p := by
  by_cases hn : 676147 ≤ p
  · exact Or.inr hn
  left
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, F7, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61 := F7 61 (by decide) (by decide) (by decide) h61d
  have hpCore : p ∉ branchCore := by
    intro h
    simp only [branchCore, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h127
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd254 : 254 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 h127
  obtain ⟨k, hk⟩ := hd254
  have hkPos : 0 < k := by omega
  have hkLt : k < 2662 := by omega
  have hkD : k ∣ p + 1 := ⟨254, by omega⟩
  have h1933 : ¬ 1933 ∣ k := by
    rintro ⟨j, hj⟩
    have hBad : p = 490981 := by omega
    have hPrime := (hP p hp).1
    rw [hBad] at hPrime
    exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 490981) (by decide) (by decide) hPrime
  have hD : k ∣ cofactorEnvelope := by
    refine supported_dvd hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqC : q ∈ branchCore := by
      by_contra hout
      have hqLt := (Nat.le_of_dvd hkPos hqk).trans_lt hkLt
      rcases small_prime_cases_of_balance hP E hm he h223 hqP hout hqLt with rfl | rfl
      · exact h1783 hqP
      · exact h1933 hqk
    refine ⟨?_, fun hSq => F6 q hq hq2 (by simpa using hq11) p hp (hSq.trans hkD)⟩
    have hqCases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
        q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
    rcases hqCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hpCore (h3 p hp hqd ▸ (by decide : 5 ∈ branchCore))).elim
    · exact (h5 p hp hqd).elim
    · exact (hpCore (F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd
        (by decide) ▸ (by decide : 223 ∈ branchCore))).elim
    · exact (hpCore (F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hqd
        (by decide) ▸ (by decide : 61 ∈ branchCore))).elim
    · decide
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    all_goals decide
  let ki : Fin 2662 := ⟨k, hkLt⟩
  have hp' : 254 * (ki : ℕ) - 1 = p := by dsimp [ki]; omega
  have hmem := prime_in_exceptions ki verified_cofactors hD (hp'.symm ▸ (hP p hp).1)
  simpa only [hp', Finset.mem_singleton] using hmem

/-- The least odd factor different from 11 cannot be assigned to 127 at 240283,
whose successor is divisible by 43. -/
theorem assigned_source127_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h223 : 223 ∈ P) (h1783 : 1783 ∉ P)
    {p : ℕ} (hp : p ∈ P) (h127 : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    676147 ≤ p := by
  rcases source127_cases_of_balance hP E hm he h223 h1783 hp h127 with rfl | h
  · exact (by decide : ¬ 127 ≤ 43).elim
      (hmin 43 (by decide) (by decide) (by decide) (by decide))
  · exact h

end OMA.Erdos1052Z11Source127Without1783
