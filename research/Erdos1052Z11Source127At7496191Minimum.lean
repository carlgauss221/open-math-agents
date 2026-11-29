import Erdos1052Z11Exclude7855711At493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source127At7496191Minimum

open scoped BigOperators
open OMA.Erdos1052Z11After1048573At493567Third (core extendedCore)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open private factorization_le_of_lt_power from Erdos1052Z11Branch223Support
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def witness : ℕ → ℕ
  | 7867903 => 29
  | 8323071 => 3
  | 10818367 => 7
  | 11444223 => 3
  | 14875255 => 5
  | 15711423 => 3
  | 15735807 => 3
  | 16646143 => 113
  | 21603207 => 3
  | 21636735 => 3
  | 22888447 => 31
  | _ => 0

private def cell (p : ℕ) : Bool :=
  if 7496191 ≤ p ∧ p < 25399999 ∧ p ≠ 7855711 ∧ p ≠ 10801603 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checked_power (i : ℕ) : Bool :=
  (List.range 5).all fun j => (List.range 2).all fun t =>
    cell (254 * (2 ^ i * 11 ^ j * 1933 ^ t) - 1)

private theorem verified (i : Fin 17) : checked_power i = true := by
  fin_cases i <;> decide +kernel

/-- If 7496191 is least outside the enlarged core and 7855711 is absent,
an assigned source of 127 is 10801603 or at least 25399999. -/
theorem assigned_source127_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : extendedCore ⊆ P) (hLeast : ∀ q ∈ P, q ∉ extendedCore → 7496191 ≤ q)
    (hNo785 : 7855711 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    p = 10801603 ∨ 25399999 ≤ p := by
  by_cases hNear : p = 10801603
  · exact Or.inl hNear
  refine Or.inr ?_
  by_contra! hlt
  have hNoCore : ∀ q ∈ extendedCore, ¬ 127 ∣ q + 1 := by decide
  have hLo := hLeast p hp (fun hq => hNoCore p hq hd)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 hd
  change p + 1 = 254 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 100000 := by omega
  have hkD : k ∣ p + 1 := ⟨254, by omega⟩
  let S : Finset ℕ := {2, 11, 1933}
  have hSupport : k.primeFactors ⊆ S := by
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
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSz := Nat.le_of_dvd hkPos hqk
    have hqCore : q ∈ extendedCore := by
      by_contra hqOut
      have := hLeast q hqP hqOut
      omega
    have hcases : ∀ q ∈ extendedCore, 127 ≤ q → q < 100000 →
        q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 ∨ q = 30271 := by
      decide
    have used (r : ℕ) (hr : r ∈ extendedCore) (hrd : q ∣ r + 1) : False :=
      hNoCore r hr (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hrd ▸ hd)
    rcases hcases q hqCore hqLo (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (used 1783 (by decide) (by decide)).elim
    · exact (used 493567 (by decide) (by decide)).elim
    · exact (used 1933 (by decide) (by decide)).elim
    · exact (used 228223 (by decide) (by decide)).elim
    · decide
    · exact (used 1331923 (by decide) (by decide)).elim
  have hform : 2 ^ k.factorization 2 * 11 ^ k.factorization 11 * 1933 ^ k.factorization 1933 = k := by
    calc
      _ = ∏ q ∈ S, q ^ k.factorization q := by
        dsimp only [S]
        rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 1933} : Finset ℕ)),
          Finset.prod_insert (by decide : (11 : ℕ) ∉ ({1933} : Finset ℕ)),
          Finset.prod_singleton, mul_assoc]
      _ = ∏ q ∈ k.primeFactors, q ^ k.factorization q := by
        symm
        apply Finset.prod_subset hSupport
        intro q _ hq
        have hz : k.factorization q = 0 := by
          by_contra hn
          exact hq (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hn)
        simp [hz]
      _ = k := prod_primeFactors_pow_self hkPos.ne'
  have ha : k.factorization 2 ≤ 16 :=
    factorization_le_of_lt_power hkPos Nat.prime_two (hkLt.trans (by decide))
  have hb : k.factorization 11 ≤ 4 :=
    factorization_le_of_lt_power hkPos (by decide) (hkLt.trans (by decide))
  have hc : k.factorization 1933 ≤ 1 := by
    by_contra! ho
    have hdq := ((by decide : Nat.Prime 1933).pow_dvd_iff_le_factorization hkPos.ne').mpr ho
    exact F6 1933 (by decide) (by decide) (by decide) p hp (by simpa only [pow_two] using hdq.trans hkD)
  have hrows := verified ⟨k.factorization 2, by omega⟩
  unfold checked_power at hrows
  have hrowJ := List.all_eq_true.mp hrows (k.factorization 11) (List.mem_range.mpr (by omega))
  have hrow := List.all_eq_true.mp hrowJ (k.factorization 1933) (List.mem_range.mpr (by omega))
  have heq : 254 * (2 ^ k.factorization 2 * 11 ^ k.factorization 11 * 1933 ^ k.factorization 1933) - 1 = p := by
    rw [hform]
    omega
  rw [heq] at hrow
  have hcond : 7496191 ≤ p ∧ p < 25399999 ∧ p ≠ 7855711 ∧ p ≠ 10801603 :=
    ⟨hLo, hlt, fun h => hNo785 (h ▸ hp), hNear⟩
  have hD := of_decide_eq_true (by simpa only [cell, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 (hP p hp).1

/-- The next assigned source after 10801603 is at least 172825647. -/
theorem assigned_source10801603_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 10801603 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 10801603 ≤ q) :
    172825647 ≤ p := by
  have h := smooth_source_cases (N := 8)
    (witness := fun k => if k = 1 then 5 else if k = 4 then 7 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11Source127At7496191Minimum
