import Erdos1052H2Z53Without6781
import Erdos1052H2Z53With6781
import Erdos1052H2Z53MersenneWith43783

/-!
# Incomplete 3391 cores for the repeated prime 53

If 3391 divides a large solution and neither of the two cores containing
13567 is complete, the remaining branch has 8191 and omits 13567.
-/

namespace OMA.Erdos1052Z53With421.Branch8191

/-- When neither 13567 core occurs in a large solution, the remaining alternatives
are 16381, or 27127 together with both Mersenne divisors. -/
theorem large_h2_3391_with_incomplete_cores {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    8191 ∣ n ∧ ¬ 13567 ∣ n ∧
      (16381 ∣ n ∨ (27127 ∣ n ∧ 131071 ∣ n ∧ 524287 ∣ n)) := by
  have h6781 : ¬ 6781 ∣ n := by
    intro h6
    have h13567 :=
      (OMA.Erdos1052Z53With421.Branch6781.large_h2_divisors_of_6781 h hS he h4 ha hd3391 h6).1
    obtain ⟨p, hp, hnp⟩ := hAbsent {7, 13, 127, 211, 421, 3391, 6781, 13567} (by decide)
    apply hnp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact hBase _ (by decide)
  have h8191 := (large_h2_3391_requires_6781_or_8191 h hS he h4 ha hd3391).resolve_left h6781
  have h13567 : ¬ 13567 ∣ n := by
    intro h13
    obtain ⟨p, hp, hnp⟩ := hAbsent {7, 13, 127, 211, 421, 3391, 8191, 13567} (by decide)
    apply hnp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact hBase _ (by decide)
  refine ⟨h8191, h13567, ?_⟩
  by_cases h16381 : 16381 ∣ n
  · exact Or.inl h16381
  · have hFurther := large_h2_8191_further_divisors h hS he h4 ha hd3391 h8191
    have h27127 := (hFurther.resolve_left h13567).resolve_left h16381
    exact Or.inr ⟨h27127, large_h2_8191_requires_both_mersenne
      h hS he h4 ha hd3391 h8191 h13567 h16381⟩


set_option maxHeartbeats 4500000 in
/-- In the 3391 and 8191 branch, 16381 with 13567 absent requires 27127. -/
theorem large_h2_8191_16381_requires_27127 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hd16381 : 16381 ∣ n) (hn13567 : ¬ 13567 ∣ n) : 27127 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      fun hc => hp53 (Finset.mem_singleton.mp hc)⟩
  have divides_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have hm : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  have he4 : 4 ≤ n.factorization 53 := (by decide : 4 ≤ 32).trans he32
  have hn13567P : 13567 ∉ P := fun hp => hn13567 (divides_of_mem hp)
  have h27127 : 27127 ∈ P := mem_27127_of_mem_16381 (P := P)
    (m := padicValNat 2 n) (e := n.factorization 53)
    hP hzP E h4 hm he4 h127 h421 h3391 h8191 h16381 hn13567P
  exact divides_of_mem h27127

/-- The incomplete cores force 27127 whether 16381 is present or absent. -/
theorem large_h2_3391_incomplete_cores_require_27127 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    8191 ∣ n ∧ ¬ 13567 ∣ n ∧ 27127 ∣ n := by
  obtain ⟨h8191, hn13567, hr⟩ :=
    large_h2_3391_with_incomplete_cores h hS he h4 ha hd3391 hBase hAbsent
  refine ⟨h8191, hn13567, ?_⟩
  rcases hr with h16381 | ⟨h27127, _, _⟩
  · exact large_h2_8191_16381_requires_27127 h hS he h4 ha hd3391 h8191 h16381 hn13567
  · exact h27127

/-- The two small divisors 16381 and 43783 cannot coexist in the incomplete cores. -/
theorem large_h2_3391_incomplete_cores_not_both_16381_43783 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    ¬ (16381 ∣ n ∧ 43783 ∣ n) := by
  rintro ⟨hd16381, hd43783⟩
  obtain ⟨hd8191, hn13567, _⟩ :=
    large_h2_3391_incomplete_cores_require_27127 h hS he h4 ha hd3391 hBase hAbsent
  exact no_large_h2_8191_16381_43783_without_13567 h hS he h4 ha
    hd3391 hd8191 hd16381 hd43783 hn13567

end OMA.Erdos1052Z53With421.Branch8191
