import Erdos1052H2Z53Required53887With16381
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)

open private core_subset from Erdos1052H2Z53Without6781

/-- The required small suppliers of 13 or 53887 increase the lower bound on
the remaining simple primes. -/
theorem additional_prime_cutoffs_with_16381_suppliers {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    let C := insert 53887 (insert 16381 (insert 27127 core8191))
    (∀ p ∈ P, p ∉ insert 176383 (insert 107773 C) → 46902 ≤ p) ∧
    (107773 ∈ P → ∀ p ∈ P, p ∉ insert 107773 C → 56460 ≤ p) ∧
    (107773 ∈ P → 176383 ∈ P → ∀ p ∈ P, p ∉ insert 176383 (insert 107773 C) → 83041 ≤ p) := by
  let C := insert 53887 (insert 16381 (insert 27127 core8191))
  have h27127 := mem_27127_of_mem_16381 hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have hC : C ⊆ P := Finset.insert_subset h53887 (Finset.insert_subset h16381
    (Finset.insert_subset h27127 (core_subset hP hzP E hm4 hm (by omega) h127 h421 h3391 h8191)))
  have hsup := mem_176383_or_107773_with_16381
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have solve {S : Finset ℕ} {b : ℕ} (hS : S ⊆ P)
      (hnum : (2 : ℚ) ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
      ∀ p ∈ P, p ∉ S → b + 1 ≤ p :=
    fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hS hnum p hp hn)
  have h107 (hs : 107773 ∈ P) :=
    solve (b := 56459) (Finset.insert_subset hs hC) (by norm_num [C, core8191, Finset.prod_insert])
  refine ⟨?_, h107, ?_⟩
  · intro p hp hn
    rcases hsup with h176 | h107773
    · exact solve (b := 46901) (Finset.insert_subset h176 hC)
        (by norm_num [C, core8191, Finset.prod_insert]) p hp (by
          intro h
          rcases Finset.mem_insert.mp h with heq | hpC
          · exact hn (Finset.mem_insert.mpr (Or.inl heq))
          · exact hn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC)))
    · exact (by decide : 46902 ≤ 56460).trans
        (h107 h107773 p hp (fun hc => hn (Finset.mem_insert_of_mem hc)))
  · intro h107773 h176383
    exact solve (b := 83040) (Finset.insert_subset h176383 (Finset.insert_subset h107773 hC))
      (by norm_num [C, core8191, Finset.prod_insert])

end OMA.Erdos1052Z53With421.Branch8191
