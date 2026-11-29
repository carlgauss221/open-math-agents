import Erdos1052Z11SmallPrimesAfter228223And524287
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source127At933151Fourth

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11SecondWith30271 (extendedCore)
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (enlargedCore)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one
  from Erdos1052Z11Branch223Support

set_option maxRecDepth 25000
set_option maxHeartbeats 5500000

private def cofactorEnvelope : ℕ := 2 ^ 13 * 11 ^ 3 * 1933

private def cofactorWitness : ℕ → ℕ
  | 2816 => 3
  | 3866 => 3
  | 3872 => 3
  | 4096 => 17
  | 5324 => 3
  | 5632 => 7
  | 7732 => 7
  | 7744 => 5
  | 8192 => 3
  | _ => 0

private def cofactorCell (k : ℕ) : Bool :=
  if 2065 ≤ k ∧ k ∣ cofactorEnvelope ∧ k ≠ 2662 then
    let p := 254 * k - 1
    let d := cofactorWitness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem cofactorChecked : (List.range 10648).all cofactorCell = true := by
  decide +kernel

private theorem cofactor_dvd_envelope {k : ℕ} (hk : 0 < k) (hbound : k < 10648)
    (hsupport : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ k →
      q ∣ cofactorEnvelope ∧ ¬ q * q ∣ k) : k ∣ cofactorEnvelope := by
  have hD : cofactorEnvelope ≠ 0 := by decide
  apply (Nat.factorization_le_iff_dvd hk.ne' hD).mp
  intro q
  by_cases hz : k.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_prime k hn)
  have hd : q ∣ k := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_dvd hn)
  by_cases hq2 : q = 2
  · subst q
    exact (factorization_le_of_lt_power hk Nat.prime_two (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp (by decide : 2 ^ 13 ∣ cofactorEnvelope))
  by_cases hq11 : q = 11
  · subst q
    have hPrime11 : Nat.Prime 11 := by decide
    exact (factorization_le_of_lt_power hk hPrime11 (by omega)).trans
      ((hPrime11.pow_dvd_iff_le_factorization hD).mp (by decide : 11 ^ 3 ∣ cofactorEnvelope))
  obtain ⟨hDq, hSq⟩ := hsupport q hq hq2 hq11 hd
  have hOne : k.factorization q ≤ 1 := by
    by_contra! hBad
    exact hSq (by simpa only [pow_two] using
      ((hq.pow_dvd_iff_le_factorization hk.ne').mpr (show 2 ≤ k.factorization q by omega)))
  exact hOne.trans ((hq.dvd_iff_one_le_factorization hD).mp hDq)

/-- With 933151 present, 676147 absent, and 524287 the third additional
prime, every simple source of 127 is at least 2704591. -/
theorem source127_ge {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : enlargedCore ⊆ P)
    (h933151 : 933151 ∈ P) (hNo676147 : 676147 ∉ P)
    (hMin : ∀ q ∈ P, q ∉ extendedCore → q ≠ 228223 → 524287 ≤ q)
    (hp : p ∈ P) (hd : 127 ∣ p + 1) : 2704591 ≤ p := by
  by_contra! hhi
  have hNoCore : ∀ q ∈ enlargedCore, ¬ 127 ∣ q + 1 := by decide +kernel
  have hOut : p ∉ enlargedCore := fun h => hNoCore p h hd
  have hpCu : p ∉ extendedCore :=
    fun h => hOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hpNe : p ≠ 228223 := fun h => hOut (h ▸ (by decide : 228223 ∈ enlargedCore))
  have hLo := hMin p hp hpCu hpNe
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide : Nat.Coprime 2 127) hd
  change p + 1 = 254 * k at hk
  have hk0 : 0 < k := by omega
  have hkLo : 2065 ≤ k := by omega
  have hkHi : k < 10648 := by omega
  have hkD : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hNo2662 : k ≠ 2662 := by
    intro h
    have heq : p = 676147 := by omega
    exact hNo676147 (heq ▸ hp)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hD : k ∣ cofactorEnvelope := by
    refine cofactor_dvd_envelope hk0 hkHi ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqSize := Nat.le_of_dvd hk0 hqk
    have hqC : q ∈ extendedCore := by
      by_contra hOut
      have hne : q ≠ 228223 := by omega
      have hqMin := hMin q hqP hOut hne
      omega
    have avoids (r : ℕ) (hr : r ∈ enlargedCore) (hrd : q ∣ r + 1) : False :=
      hOut (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hrd ▸ hr)
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    simp only [extendedCore, core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · omega
    · exact (hOut (h3 p hp hqd ▸ (by decide : 5 ∈ enlargedCore))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoids 223 (by decide) (by decide)).elim
    · exact (avoids 61 (by decide) (by decide)).elim
    · exact (avoids 30271 (by decide) (by decide)).elim
    · exact (F8 61 hq hq2 (by decide) (sixty_one_dvd_eleven_pow_add_one he) p hp hqd).elim
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 hq hq2 (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (avoids 1783 (by decide) (by decide)).elim
    · have heq := F3 241 hq hq2 (by decide) p hp 933151 h933151 hqd (by decide)
      exact ((by decide : ¬ (127 : ℕ) ∣ 933151 + 1) (heq ▸ hd)).elim
    · exact (avoids 1933 (by decide) (by decide)).elim
    · exact (avoids 228223 (by decide) (by decide)).elim
    · decide
  have hrow := List.all_eq_true.mp cofactorChecked k (List.mem_range.mpr hkHi)
  have heq : 254 * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have cond : 2065 ≤ k ∧ k ∣ cofactorEnvelope ∧ k ≠ 2662 := ⟨hkLo, hD, hNo2662⟩
  have hfac : 1 < cofactorWitness k ∧ cofactorWitness k < p ∧ cofactorWitness k ∣ p :=
    of_decide_eq_true (by simpa only [cofactorCell, if_pos cond, heq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 (hP p hp).1

end OMA.Erdos1052Z11Source127At933151Fourth
