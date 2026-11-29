import Erdos1052H2Z53After16777183
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open private ratio from Erdos1052H2Z53With6781
open private close_53887_weight_balance_with_tail core_subset weightFor weightProductForExceptions
  from Erdos1052H2Z53After4194271
open private extendedLeafExceptions leafTailWithExtendedExceptions leaf_tail_parity_bound_with_extended_exceptions
  chainAfter16777183 openSourcesAfter16777183 from Erdos1052H2Z53After16777183

private abbrev core := insert 33554167 (insert 16777183 coreWith4194271Without1048573)

private def chain (p : ℕ) : List ℕ :=
  if p = 131071 then [131071, 4194271, 33554167]
  else if p = 4194271 then [4194271, 33554167]
  else chainAfter16777183 p

private def openSources : Finset ℕ := insert 33554167 (openSourcesAfter16777183.erase 4194271)

private def omitted : Finset ℕ := {31, 8191, 92045311, 152450047, 252495391}

private def weight (p : ℕ) : ℚ :=
  if p ∈ omitted then 1 else weightFor core chain (fun _ => 1073741824) p

private theorem omitted_small : ∀ p ∈ omitted, p ∉ core ∧ p < 1073741824 := by decide +kernel

private theorem core_weights : ∀ p ∈ core,
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges : ∀ c ∈ core, ∀ p ∈ core, c ∣ p + 1 →
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by decide +kernel

private theorem open_source_weights : ∀ c ∈ openSources,
    (1 + 1 / (c : ℚ)) * ratio 1073741824 ≤ weight c := by decide +kernel

private theorem known_or_open : ∀ c ∈ core,
    c = 5 ∨ c ∈ openSources ∨ ∃ p ∈ core, c ∣ p + 1 := by decide +kernel

private theorem product_lt_two :
    weightProductForExceptions extendedLeafExceptions leafTailWithExtendedExceptions weight < 2 := by
  decide +kernel

/-- With 16777183 present, the balance forces a simple prime below 2^30
    beyond the core containing both 16777183 and 33554167. -/
theorem exists_third_additional_simple_prime_below_2_pow_30_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ insert 33554167 (insert 16777183 coreWith4194271Without1048573) ∧
      p < 1073741824 := by
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ core → 1073741824 ≤ p :=
    fun p hp hc => not_lt.mp (fun h => hn ⟨p, hp, hc, h⟩)
  obtain ⟨u, hu, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : core ⊆ P :=
    Finset.insert_subset hu (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573))
  have hOmitted : ∀ p ∈ P, p ∉ omitted := by
    intro p hp ho
    obtain ⟨hpOut, hpLt⟩ := omitted_small p ho
    exact (not_le_of_gt hpLt) (hfar p hp hpOut)
  have hOutside : ∀ p ∈ P, p ∉ core → weight p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> exact hOmitted _ hp (by decide)
    rw [weight, if_neg (hOmitted p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ core
    · exact core_weights p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ core
    · by_cases hpCore : p ∈ core
      · exact core_edges c hcCore p hpCore hd
      rcases known_or_open c hcCore with rfl | hOpen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · exact far_step (by decide : 2 ≤ 1073741824) (hfar p hp hpCore) (hBd p hp).2
          (open_source_weights c hOpen)
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hCore hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_with_tail (by decide +kernel) (fun _ => leaf_tail_parity_bound_with_extended_exceptions)
    hP hK E ((by decide : 39 ≤ 42).trans hm42) he weight hBd hStep
    (by decide +kernel) (by decide +kernel) product_lt_two

end OMA.Erdos1052Z53With421.Branch6781
