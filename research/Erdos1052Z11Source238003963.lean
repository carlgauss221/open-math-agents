import Erdos1052Z11SourceAfter2704591
import Erdos1052Z11Source127Without1783
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source238003963

open scoped BigOperators
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.Erdos1052Z11SourceAfter2704591
  (core2704591 core5409181 further_prime_ge_of_5409181)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private no_source_of_odd_period supported_eleven from Erdos1052Z11UniqueSource862117
open private supported_dvd from Erdos1052Z11Source127Without1783
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

private def envelope : ℕ := 2 ^ 11 * 11 ^ 3

private def witness : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 3557
  | 32 => 3
  | 44 => 3
  | 64 => 17
  | 88 => 7
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 13
  | 1331 => 3
  | 1408 => 31
  | _ => 0

private def cell (k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ envelope ∧ k ≠ 352 ∧ k ≠ 484 then
    let p := 476007926 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked : (List.range 1933).all cell = true := by decide +kernel

/-- Every simple source of 238003963 is one of the two smallest candidates
or is at least 920123320957. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : core2704591 ⊆ P) (h5409181 : 5409181 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 238003963 ∣ p + 1) :
    p = 167554789951 ∨ p = 230387836183 ∨ 920123320957 ≤ p := by
  by_cases heq352 : p = 167554789951
  · exact Or.inl heq352
  by_cases heq484 : p = 230387836183
  · exact Or.inr (Or.inl heq484)
  right
  right
  by_contra! hlt
  have hFull : core5409181 ⊆ P := Finset.insert_subset h5409181 hC
  have hLow := further_prime_ge_of_5409181 hP E hC h5409181
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 11)).mp
        (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5 : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide +kernel) hd
  change p + 1 = 476007926 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 1933 := by omega
  have hkD : k ∣ p + 1 := ⟨476007926, by omega⟩
  have hEnv : k ∣ envelope := by
    refine supported_dvd hkPos (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqCore : q ∈ core5409181 := by
      by_contra hOut
      have := hLow q hqP hOut
      omega
    have hCases := (by decide +kernel : ∀ r ∈ core5409181, r < 1933 →
      r ≠ 2 → r ≠ 11 → r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 31 ∨ r = 43 ∨ r = 61 ∨ r = 127 ∨ r = 223 ∨ r = 241 ∨ r = 967 ∨ r = 1783) q hqCore (hqSize.trans_lt hkLt) hq2 hq11
    exfalso
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := F3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 5 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 5 + 1) (eq ▸ hd)
    · exact F4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) h5 p hp hqd
    · have eq := F3 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 223 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 223 + 1) (eq ▸ hd)
    · have eq := F3 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 61 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 61 + 1) (eq ▸ hd)
    · have eq := F3 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 30271 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 30271 + 1) (eq ▸ hd)
    · exact F8 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd
    · have eq := F3 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 2704591 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 2704591 + 1) (eq ▸ hd)
    · have eq := F3 223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 1783 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 1783 + 1) (eq ▸ hd)
    · have eq := F3 241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 493567 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 493567 + 1) (eq ▸ hd)
    · have eq := F3 967 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 1933 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 1933 + 1) (eq ▸ hd)
    · have eq := F3 1783 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 228223 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 238003963 ∣ 228223 + 1) (eq ▸ hd)
  have hkNe352 : k ≠ 352 := by
    intro heq
    exact heq352 (by omega)
  have hkNe484 : k ≠ 484 := by
    intro heq
    exact heq484 (by omega)
  have hrow := List.all_eq_true.mp checked k (List.mem_range.mpr hkLt)
  have hEq : 476007926 * k - 1 = p := by omega
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (show 0 < k ∧ k ∣ envelope ∧ k ≠ 352 ∧ k ≠ 484 from ⟨hkPos, hEnv, hkNe352, hkNe484⟩), hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

private theorem no_even_seed {a k : ℕ} (hPrime : Nat.Prime 238003963)
    (hNotDvd : ¬ 238003963 ∣ a) (hEven : k % 2 = 0) : ¬ 238003963 ∣ a ^ k + 1 := by
  let _ : Fact (Nat.Prime 238003963) := ⟨hPrime⟩
  have hNonzero : (a : ZMod 238003963) ≠ 0 := fun h =>
    hNotDvd ((ZMod.natCast_eq_zero_iff a 238003963).mp h)
  have hPeriod : ((a ^ 2 : ℕ) : ZMod 238003963) ^ 119001981 = 1 := by
    rw [Nat.cast_pow, ← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hNonzero
  have hNe : (-1 : ZMod 238003963) ≠ 1 := by
    intro h
    have ht : (1 : ZMod 238003963) + 1 = 0 := by
      simpa using (congrArg (fun z : ZMod 238003963 => z + 1) h).symm
    rw [one_add_one_eq_two] at ht
    exact (by decide +kernel : ¬ 238003963 ∣ 2)
      ((ZMod.natCast_eq_zero_iff 2 238003963).mp ht)
  have hNo := no_source_of_odd_period (k := k / 2) hPeriod (by decide +kernel) hNe
  rw [← pow_mul, show 2 * (k / 2) = k by omega] at hNo
  exact hNo

/-- The simple source exists uniquely and has the certified alternatives, since
the two seed exponents are even. -/
theorem unique_source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : core2704591 ⊆ P)
    (h5409181 : 5409181 ∈ P) (h238003963 : 238003963 ∈ P) :
    ∃! p, p ∈ P ∧ 238003963 ∣ p + 1 ∧
      (p = 167554789951 ∨ p = 230387836183 ∨ 920123320957 ≤ p) := by
  have hPrime := (hP _ h238003963).1
  have hb : ¬ 238003963 ∣ 2 ^ m + 1 :=
    no_even_seed hPrime (by decide +kernel) (by omega)
  have he : ¬ 238003963 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_even_seed hPrime (by decide +kernel) (by omega)
  have hd : 238003963 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h238003963).mul_left _
  have hProd := (hPrime.dvd_mul.mp hd).resolve_left
    (fun h => (hPrime.dvd_mul.mp h).elim hb he)
  obtain ⟨p, hp, hSrc⟩ := (hPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hProd
  have F3 := (facts hP (supported_eleven (e := e)) E).2.2.1
  refine ⟨p, ⟨hp, hSrc, source_cases_of_balance hP E hm4 he4 hC h5409181 hp hSrc⟩, ?_⟩
  intro r hr
  exact F3 238003963 hPrime (by decide +kernel) (by decide +kernel) r hr.1 p hp hr.2.1 hSrc

end OMA.Erdos1052Z11Source238003963
