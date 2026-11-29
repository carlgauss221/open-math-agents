import Erdos1052Z11Source127At933151Fourth
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source127After1331923

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11SecondWith30271 (extendedCore)
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (enlargedCore)
open OMA.Erdos1052Z11Source127At933151Fourth (source127_ge)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one
  from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

private def oddCofactors : List ℕ := [1, 1933]

private theorem cofactor_shape {k : ℕ} (hk0 : 0 < k) (hkHi : k < 47245)
    (hs : k.primeFactors ⊆ ({2, 11, 1933} : Finset ℕ)) :
    ∃ a ≤ 15, ∃ b ≤ 4, ∃ c ∈ oddCofactors, 2 ^ a * 11 ^ b * c = k := by
  let S : Finset ℕ := {2, 11, 1933}
  have hprod : ∏ q ∈ S, q ^ k.factorization q = k := by
    calc
      _ = ∏ q ∈ k.primeFactors, q ^ k.factorization q := by
        symm
        apply Finset.prod_subset hs
        intro q _ hq
        have hz : k.factorization q = 0 := by
          by_contra hh
          exact hq (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hh)
        simp [hz]
      _ = k := prod_primeFactors_pow_self hk0.ne'
  have ha := factorization_le_of_lt_power (a := 15) hk0 Nat.prime_two (hkHi.trans (by decide))
  have hb := factorization_le_of_lt_power (a := 4) hk0 (by decide : (11 : ℕ).Prime)
    (hkHi.trans (by decide))
  have hc := factorization_le_of_lt_power (a := 1) hk0 (by decide : (1933 : ℕ).Prime)
    (hkHi.trans (by decide))
  let c := 1933 ^ k.factorization 1933
  have hcMem : c ∈ oddCofactors := by
    have hcCases : k.factorization 1933 = 0 ∨ k.factorization 1933 = 1 := by omega
    rcases hcCases with heq | heq <;> simp [c, oddCofactors, heq]
  have hform : 2 ^ k.factorization 2 * 11 ^ k.factorization 11 * c = k := by
    dsimp only [S] at hprod
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hprod
    simpa only [c, mul_assoc] using hprod
  exact ⟨k.factorization 2, ha, k.factorization 11, hb, c, hcMem, hform⟩

private def witness : ℕ → ℕ
  | 11264 => 3
  | 14641 => 7
  | 15464 => 3
  | 15488 => 3
  | 16384 => 5
  | 21263 => 3
  | 21296 => 3
  | 29282 => 3
  | 30976 => 29
  | 32768 => 3
  | 42592 => 7
  | 45056 => 3
  | _ => 0

private def row (k : ℕ) : Bool :=
  if 10648 ≤ k ∧ k < 47245 ∧ k ≠ 10648 ∧ k ≠ 22528 ∧ k ≠ 30928 ∧ k ≠ 42526 then
    let p := 254 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedExponent (a : ℕ) : Bool :=
  (List.range 5).all (fun b => oddCofactors.all (fun c => row (2 ^ a * 11 ^ b * c)))

private theorem checked (a : Fin 16) : checkedExponent a = true := by
  fin_cases a <;> decide +kernel

private theorem cases_of_cofactor {p k : ℕ} (hp : p.Prime)
    (hk : p + 1 = 254 * k) (hkLo : 10648 ≤ k) (hkHi : k < 47245)
    (hs : k.primeFactors ⊆ ({2, 11, 1933} : Finset ℕ)) :
    p = 2704591 ∨ p = 5722111 ∨ p = 7855711 ∨ p = 10801603 := by
  by_cases h1 : k = 10648
  · exact Or.inl (by omega)
  by_cases h2 : k = 22528
  · exact Or.inr (Or.inl (by omega))
  by_cases h3 : k = 30928
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  by_cases h4 : k = 42526
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  obtain ⟨a, ha, b, hb, c, hc, hf⟩ := cofactor_shape (by omega) hkHi hs
  have hv : checkedExponent a = true := checked ⟨a, by omega⟩
  unfold checkedExponent at hv
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hv b (List.mem_range.mpr (by omega))) c hc
  rw [hf] at hrow
  have heq : 254 * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have cond : 10648 ≤ k ∧ k < 47245 ∧ k ≠ 10648 ∧ k ≠ 22528 ∧ k ≠ 30928 ∧ k ≠ 42526 :=
    ⟨hkLo, hkHi, h1, h2, h3, h4⟩
  have hfac : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [row, if_pos cond, heq] using hrow)
  exact (Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 hp).elim

/-- In the 933151 fourth-minimum branch with 1331923 present, every
simple source of 127 below 12000000 is in the four-element list. -/
theorem source127_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : enlargedCore ⊆ P)
    (h933151 : 933151 ∈ P) (h1331923 : 1331923 ∈ P)
    (hMinThird : ∀ q ∈ P, q ∉ extendedCore → q ≠ 228223 → 524287 ≤ q)
    (hMinFourth : ∀ q ∈ P, q ∉ enlargedCore → 933151 ≤ q)
    (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 2704591 ∨ p = 5722111 ∨ p = 7855711 ∨ p = 10801603 ∨ 12000000 ≤ p := by
  by_cases hFar : 12000000 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr hFar)))
  have hhi := Nat.lt_of_not_ge hFar
  have hNo676147 : 676147 ∉ P :=
    fun h => (by decide : ¬ 933151 ≤ 676147) (hMinFourth 676147 h (by decide))
  have hLo := source127_ge hP E hm he hC h933151 hNo676147 hMinThird hp hd
  have hNoCore : ∀ q ∈ enlargedCore, ¬ 127 ∣ q + 1 := by decide +kernel
  have hOut : p ∉ enlargedCore := fun h => hNoCore p h hd
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide : Nat.Coprime 2 127) hd
  change p + 1 = 254 * k at hk
  have hk0 : 0 < k := by omega
  have hkLo : 10648 ≤ k := by omega
  have hkHi : k < 47245 := by omega
  have hkD : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hSupport : k.primeFactors ⊆ ({2, 11, 1933} : Finset ℕ) := by
    intro q hqMem
    obtain ⟨hq, hqk, _⟩ := Nat.mem_primeFactors.mp hqMem
    by_cases hq2 : q = 2
    · subst q
      decide
    by_cases hq11 : q = 11
    · subst q
      decide
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqSize := Nat.le_of_dvd hk0 hqk
    have hqC : q ∈ extendedCore := by
      by_contra hOut
      have hne : q ≠ 228223 := by omega
      have hqMin := hMinThird q hqP hOut hne
      omega
    have avoidsCommon (r : ℕ) (hr : r ∈ enlargedCore) (hrd : q ∣ r + 1) : False :=
      hOut (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hrd ▸ hr)
    have avoidsExtra (r : ℕ) (hr : r ∈ P) (hrd : q ∣ r + 1) (hNo : ¬ 127 ∣ r + 1) :
        False :=
      hNo (F3 q hq hq2 (by simpa using hq11) p hp r hr hqd hrd ▸ hd)
    simp only [extendedCore, core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact (avoidsExtra 1331923 h1331923 (by decide) (by decide)).elim
    · exact (hOut (h3 p hp hqd ▸ (by decide : 5 ∈ enlargedCore))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoidsCommon 223 (by decide) (by decide)).elim
    · exact (avoidsCommon 61 (by decide) (by decide)).elim
    · exact (avoidsCommon 30271 (by decide) (by decide)).elim
    · exact (F8 61 hq hq2 (by decide) (sixty_one_dvd_eleven_pow_add_one he) p hp hqd).elim
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 hq hq2 (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (avoidsCommon 1783 (by decide) (by decide)).elim
    · exact (avoidsExtra 933151 h933151 (by decide) (by decide)).elim
    · exact (avoidsCommon 1933 (by decide) (by decide)).elim
    · exact (avoidsCommon 228223 (by decide) (by decide)).elim
    · decide
  rcases cases_of_cofactor (hP p hp).1 hk hkLo hkHi hSupport with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

end OMA.Erdos1052Z11Source127After1331923
