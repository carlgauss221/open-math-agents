import Erdos1052H2Z53Complete8191Pair1462Balance

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- Conditional cutoff after two of the four tested sources, in increasing order. -/
def floorAfterTwoMore1462PairSources (p q : ℕ) : ℕ :=
  if p = 23556639487 ∧ q = 38722222303 then 268337444014 else
  if p = 23556639487 ∧ q = 46755463687 then 122492871955 else
  if p = 28451979781 ∧ q = 38722222303 then 90656992950 else 0

private theorem pair_cutoff_arithmetic :
    ∀ p ∈ nextCandidatesAfter1462302223And2944909171,
      ∀ q ∈ nextCandidatesAfter1462302223And2944909171, p < q →
        ((p = 28451979781 ∨ p = 38722222303) ∧ q = 46755463687) ∨
        (2 : ℚ) ≤ ∏ r ∈ insert p (insert q coreAfter1462302223And2944909171), (1 + 1 / (r : ℚ)) ∨
        (0 < floorAfterTwoMore1462PairSources p q ∧
          (2 : ℚ) ≤ (1 + 1 / ((floorAfterTwoMore1462PairSources p q - 1 : ℕ) : ℚ)) *
            ∏ r ∈ insert p (insert q coreAfter1462302223And2944909171), (1 + 1 / (r : ℚ))) := by
  decide +kernel

/-- Only three pairs of the four next candidates are possible, and each excludes all third candidates. -/
theorem next_source_pair_cutoffs_after_1462302223_and_2944909171 {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hCore : coreAfter1462302223And2944909171 ⊆ P)
    (hp : p ∈ P) (hq : q ∈ P)
    (hpC : p ∈ nextCandidatesAfter1462302223And2944909171)
    (hqC : q ∈ nextCandidatesAfter1462302223And2944909171) (hpq : p < q) :
    0 < floorAfterTwoMore1462PairSources p q ∧
      (∀ r ∈ P, r ∉ insert p (insert q coreAfter1462302223And2944909171) →
        floorAfterTwoMore1462PairSources p q ≤ r) ∧
      ∀ r ∈ P, r ∈ nextCandidatesAfter1462302223And2944909171 → r = p ∨ r = q := by
  have hz : Nat.Prime 53 := by norm_num
  have hPQ := Finset.insert_subset hp (Finset.insert_subset hq hCore)
  rcases pair_cutoff_arithmetic p hpC q hqC hpq with ⟨hbad, rfl⟩ | hbad | ⟨hpos,hprod⟩
  · have hK : ∀ a : ℕ, a.Prime → a ∣ 53 ^ e → a ∈ ({53} : Finset ℕ) := fun a ha hd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq ha hz).mp (ha.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    rcases hbad with rfl | rfl
    · have hc : 13567 ∈ P := hCore (by decide)
      exact (ne_of_lt hpq (F3 13567 (hP _ hc).1 (by decide) (by decide) _ hp _ hq
        (by decide) (by decide))).elim
    · have hc : 430783 ∈ P := hCore (by decide)
      exact (ne_of_lt hpq (F3 430783 (hP _ hc).1 (by decide) (by decide) _ hp _ hq
        (by decide) (by decide))).elim
  · exact (lower_kill hP hz E hPQ hbad).elim
  have hfloor : ∀ r ∈ P, r ∉ insert p (insert q coreAfter1462302223And2944909171) →
      floorAfterTwoMore1462PairSources p q ≤ r := by
    intro r hr hrS
    have h := lower_prod_cutoff hP hz E hPQ hprod r hr hrS
    omega
  refine ⟨hpos, hfloor, ?_⟩
  intro r hr hrC
  by_contra! hnot
  have hOutside : ∀ a ∈ nextCandidatesAfter1462302223And2944909171,
      a ∉ coreAfter1462302223And2944909171 := by decide
  have hrS : r ∉ insert p (insert q coreAfter1462302223And2944909171) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hnot.1, hnot.2, hOutside r hrC⟩
  have hLarge : ∀ a ∈ nextCandidatesAfter1462302223And2944909171,
      ∀ b ∈ nextCandidatesAfter1462302223And2944909171, 0 < floorAfterTwoMore1462PairSources a b →
      ∀ c ∈ nextCandidatesAfter1462302223And2944909171, c < floorAfterTwoMore1462PairSources a b :=
    by decide +kernel
  exact (not_le_of_gt (hLarge p hpC q hqC hpos r hrC)) (hfloor r hr hrS)

end OMA.Erdos1052Z53With421.Branch8191
