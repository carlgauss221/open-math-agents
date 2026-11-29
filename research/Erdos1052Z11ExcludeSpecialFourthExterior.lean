import Erdos1052Z11FourthExteriorCandidateCases
import Erdos1052Z11SpecialFourthRestriction
import Erdos1052Z11PrimePureTail
import Erdos1052Z11ExcludeSpecialFourthCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeSpecialFourthExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11FourthExteriorAfterCore45 (far_fourth_prime_cases)
open OMA.Erdos1052Z11FourthExteriorCandidateCases
  (fourthCandidates fourth_candidate_counts far_fourth_candidate_cases)
open OMA.Erdos1052Z11SpecialFourthRestriction (far_fourth_special_abundance)
open OMA.Erdos1052Z11PrimePureTail (prime_pure_prod_le)
open OMA.Erdos1052Z11ExcludeSpecialFourthCaps (sharp_cap_of_prefix)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

set_option maxRecDepth 18000
set_option maxHeartbeats 700000

theorem fourth_candidate_counts_without_special :
    ((fourthCandidates 57541523965341613).erase 1149339649797187947661).card = 68 ∧
      ((fourthCandidates 57541523968855453).erase 1149339649797187947661).card = 62 := by
  have hMem (b : ℕ) : 1149339649797187947661 ∈ fourthCandidates b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), by decide⟩
  constructor
  · rw [Finset.card_erase_of_mem (hMem _), fourth_candidate_counts.1]
  · rw [Finset.card_erase_of_mem (hMem _), fourth_candidate_counts.2]

private theorem minima_eq {D : Finset ℕ} {p q : ℕ} (hp : p ∈ D) (hq : q ∈ D)
    (hMinP : ∀ t ∈ D, p ≤ t) (hMinQ : ∀ t ∈ D, q ≤ t) :
    p = q :=
  (hMinP q hq).antisymm (hMinQ p hp)

/-- The first four exterior primes have successors supported by the original core
apart from 2 and 11. The fourth belongs to the list with the supplying case erased. -/
theorem far_fourth_cases_without_special {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ r < 4000000000000000000000 ∧ s < 200000000000000000000000 ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      s ∈ (fourthCandidates b).erase 1149339649797187947661 ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 → t ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hsHi,
    hFirst, hSecond, hThird, hFourth, hFactorsR, hFactorsS, _, hLow⟩ :=
    far_fourth_prime_cases h hS hm4 he4 hb hCore hAbsent
  have hsNe : s ≠ 1149339649797187947661 := by
    intro hsEq
    obtain ⟨p', hp', q', hq', r', hr', s', hs', _, _, _,
      hFirst', hSecond', hThird', hFourth', hSpecial⟩ :=
      far_fourth_special_abundance h hS hm4 he4 hb hCore hAbsent (prime_pure_prod_le le_rfl)
    have hpEq := minima_eq hp hp' hFirst hFirst'
    subst p'
    have hqEq := minima_eq hq hq' hSecond hSecond'
    subst q'
    have hrEq := minima_eq hr hr' hThird hThird'
    subst r'
    have hsOrderEq := minima_eq hs hs' hFourth hFourth'
    subst s'
    obtain ⟨hPrefix, hLower⟩ := hSpecial hsEq
    exact (not_lt_of_ge hLower) (sharp_cap_of_prefix hb hPrefix)
  obtain ⟨p', hp', q', hq', r', hr', s', hs', _, _, _, _, _, _, _,
    hFirst', hSecond', hThird', hFourth', hsList, _, hHigh⟩ :=
    far_fourth_candidate_cases h hS hm4 he4 hb hCore hAbsent
  have hpEq := minima_eq hp hp' hFirst hFirst'
  subst p'
  have hqEq := minima_eq hq hq' hSecond hSecond'
  subst q'
  have hrEq := minima_eq hr hr' hThird hThird'
  subst r'
  have hsEq := minima_eq hs hs' hFourth hFourth'
  subst s'
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hMinSupport {D : Finset ℕ} {x : ℕ} (hx : x ∈ P) (hMin : ∀ t ∈ P \ D, x ≤ t) :
      ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 → t ∈ D := by
    have hTwice : x + 1 < 2 * x := by
      simpa only [two_mul] using Nat.add_lt_add_left (hP x hx).1.one_lt x
    exact factors_in_core_of_lt_twice_floor hP E
      (fun t ht htOut => hMin t (Finset.mem_sdiff.mpr ⟨ht, htOut⟩)) hx hTwice
  have hFactorsP := hMinSupport (D := C) (Finset.mem_sdiff.mp hp).1 hFirst
  have hFactorsQ' := hMinSupport (D := insert p C) (Finset.mem_sdiff.mp hq).1 hSecond
  have hIndependent : (p, q) ∈ independentPairs b := (Finset.mem_filter.mp hPair).1
  have hCompatible : compatible b p q := (Finset.mem_filter.mp hIndependent).2
  have hFactorsQ (t : ℕ) (htPrime : t.Prime) (htTwo : t ≠ 2) (htEleven : t ≠ 11)
      (htDiv : t ∣ q + 1) : t ∈ C :=
    (Finset.mem_insert.mp (hFactorsQ' t htPrime htTwo htEleven htDiv)).resolve_left
      (fun hEq => hCompatible.2.1 (hEq ▸ htDiv))
  have hFactorsFourth (t : ℕ) (htPrime : t.Prime) (htTwo : t ≠ 2) (htEleven : t ≠ 11)
      (htDiv : t ∣ s + 1) : t ∈ C := by
    by_cases hsLow : s < 6700000000000000000000
    · have hNoPrior (u : ℕ) (hu : u ∈ ({p, q, r} : Finset ℕ)) (huDiv : u ∣ s + 1) : False :=
        hsNe ((hLow hsLow).2 ⟨u, hu, huDiv⟩).1
      rcases Finset.mem_insert.mp (hFactorsS t htPrime htTwo htEleven htDiv) with htR | htIn
      · exact (hNoPrior r (by simp) (htR ▸ htDiv)).elim
      rcases Finset.mem_insert.mp htIn with htQ | htIn
      · exact (hNoPrior q (by simp) (htQ ▸ htDiv)).elim
      exact (Finset.mem_insert.mp htIn).resolve_left
        (fun htP => hNoPrior p (by simp) (htP ▸ htDiv))
    · exact (hHigh (Nat.le_of_not_gt hsLow)).2.2.1 t htPrime htTwo htEleven htDiv
  refine ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hsHi,
    hFirst, hSecond, hThird, hFourth, Finset.mem_erase.mpr ⟨hsNe, hsList⟩, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hFactorsP
  · exact hFactorsQ
  · exact hFactorsR
  · exact hFactorsFourth

end OMA.Erdos1052Z11ExcludeSpecialFourthExterior
