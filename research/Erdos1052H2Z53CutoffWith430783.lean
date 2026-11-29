import Erdos1052H2Z53SmallSuppliersWith433981

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The known simple divisors in the branch without 107773 or 1048573. -/
def coreWith430783 : Finset ℕ := insert 430783 coreWithout107773With433981

private theorem core_with_430783_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    coreWith430783 ⊆ P := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm (by omega) h127 h421 h3391 h6781
  have hcore : core6781 ⊆ P := by
    intro p hp
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h131071 := mem_131071_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hS : coreWith53887And131071 ⊆ P := Finset.insert_subset h131071 (Finset.insert_subset h53887 hcore)
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h524287 := mem_524287_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h433981 := mem_433981_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hU : coreWithout107773With433981 ⊆ P :=
    Finset.insert_subset h433981 (Finset.insert_subset h524287 (Finset.insert_subset h216991 hS))
  have h430783 := (mem_430783_or_1048573_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773).resolve_right hn1048573
  exact Finset.insert_subset h430783 hU

/-- Every other simple prime in this branch is at least 142062. -/
theorem additional_prime_bound_with_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ p ∈ P, p ∉ coreWith430783 → 142062 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  have hbig := core_with_430783_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887
    hn107773 hn1048573
  have hcut : (2 : ℚ) ≤ (1 + 1 / (142061 : ℚ)) *
      ∏ p ∈ coreWith430783, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith430783, coreWithout107773With433981, coreWithout107773With524287,
      coreWithout107773With216991, coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hbig hcut p hp hn)


/-- The enlarged forced set if 176383 occurs. -/
def coreWith430783And176383Conditional : Finset ℕ := insert 176383 coreWith430783

/-- If 176383 is present as well, every other simple prime is at least 730087. -/
theorem additional_prime_bound_if_176383 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h176383 : 176383 ∈ P) : ∀ p ∈ P, p ∉ coreWith430783And176383Conditional → 730087 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  have hbig : coreWith430783And176383Conditional ⊆ P :=
    Finset.insert_subset h176383 (core_with_430783_subset hP hzP E hm4 hm he h127 h421 h3391 h6781
      h53887 hn107773 hn1048573)
  have hcut : (2 : ℚ) ≤ (1 + 1 / (730086 : ℚ)) *
      ∏ p ∈ coreWith430783And176383Conditional, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hbig hcut p hp hn)

end OMA.Erdos1052Z53With421.Branch6781
