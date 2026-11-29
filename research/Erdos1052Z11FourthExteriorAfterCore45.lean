import Erdos1052Z11ExcludeSpecialThirdExterior
import Erdos1052Z11ExteriorCapAfterThreeInserts
import Erdos1052Z11FourthExteriorCaps
import Erdos1052Z11SupportedAfterFarInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExcludeSpecialThirdExterior (far_third_cases_without_special)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pure_prod_le)
open OMA.Erdos1052Z11PureSuccessorTail (pure_successor_prod_le)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FourthExteriorCaps
  (fourthBands fourthPureBound fourth_cap third_data uniform_tail_lt_one)
open OMA.Erdos1052Z11ExteriorCapAfterThreeInserts (least_exterior_after_three_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11SupportedAfterFarInserts (supported_cases_after_far_inserts)
open private B from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

private theorem fourth_pure_prod_le {L : ℕ} (hL : 1149339649797187947662 ≤ L)
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ L ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ fourthPureBound L := by
  by_cases hEq : L = 200000000000000000000000
  · subst L
    rw [fourthPureBound, if_pos rfl]
    exact pure_successor_prod_le (by decide) (fun p hp => (hR p hp).2) hShape uniform_tail_lt_one
  · rw [fourthPureBound, if_neg hEq]
    exact pure_prod_le hL R hR hShape

/-- The fourth minimum exists below any cutoff whose two lower bounds apply. -/
theorem fourth_exterior_lt_of_balance {m e b p q r qFloor rFloor L : ℕ} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P \ coreWith2179742219647188991 b)
    (hq : q ∈ P \ insert p (coreWith2179742219647188991 b))
    (hr : r ∈ P \ insert q (insert p (coreWith2179742219647188991 b)))
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : qFloor ≤ q) (hrFloor : rFloor ≤ r)
    (hBand : (qFloor, rFloor, L) ∈ fourthBands) :
    let C := insert r (insert q (insert p (coreWith2179742219647188991 b)))
    ∃ s ∈ P \ C, s < L ∧ (∀ t ∈ P \ C, s ≤ t) ∧
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 → t ∈ C) := by
  have hData : ∀ u ∈ fourthBands, 0 < u.1 ∧ 0 < u.2.1 ∧
      1149339649797187947662 ≤ u.2.2 := by decide +kernel
  obtain ⟨hQ, hR, hL⟩ := hData (qFloor, rFloor, L) hBand
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hCard : (availableCoreFactors (coreWith2179742219647188991 b)).card + 3 ≤ 20 := by
    rw [available_count b hb]
  exact least_exterior_after_three_insert_lt_of_pure_cap hP E hCore hpP hpOut hqP hqOut hrP hrOut
    (by decide) hpFloor hQ hqFloor hR hrFloor hCard hm he
    ((by decide : 3 ≤ 1149339649797187947662).trans hL) (fourth_pure_prod_le hL) (fourth_cap hb hBand)

/-- The fourth exterior prime has a uniform upper bound, a supported successor,
and stronger bounds for the indicated second- and third-prime floors. -/
theorem far_fourth_prime_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ r + 1 → t ∈ C) ∧
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 → t ∈ insert r (insert q (insert p C))) ∧
      (∀ a d L : ℕ, (a, d, L) ∈ fourthBands → a ≤ q → d ≤ r → s < L) ∧
      (s < 6700000000000000000000 →
        s ∈ thirdCandidates b ∧ ((∃ t ∈ ({p, q, r} : Finset ℕ), t ∣ s + 1) →
          s = 1149339649797187947661 ∧ 574669824898593973831 ∈ ({p, q, r} : Finset ℕ))) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, _, hrHi,
    hFirst, hSecond, hThird, hFourth, hFactorsR⟩ :=
    far_third_cases_without_special h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hFloor : ∀ b ∈ partners, ∀ p ∈ farCandidates b, 58922351164924629223 ≤ p := by
    decide +kernel
  have hpFloor := hFloor b hb p hpFar
  obtain ⟨hqFloor, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hrFar, hrFloor⟩ := third_data hb hrList hrHi (hqFloor.trans_lt hqr)
  have hCutoffs (a d L : ℕ) (hBand : (a, d, L) ∈ fourthBands) (ha : a ≤ q) (hd : d ≤ r) :
      s < L := by
    obtain ⟨u, hu, huHi, _, _⟩ :=
      fourth_exterior_lt_of_balance hP E hm4 he4 hb hCoreP hp hq hr hpFloor ha hd hBand
    exact (hFourth u hu).trans_lt huHi
  obtain ⟨u, hu, huHi, hMin, hFactors⟩ :=
    fourth_exterior_lt_of_balance (L := 200000000000000000000000)
      hP E hm4 he4 hb hCoreP hp hq hr hpFloor hqFloor hrFloor (by decide +kernel)
  have hEq : u = s := (hMin s hs).antisymm (hFourth u hu)
  rw [hEq] at huHi hFactors
  refine ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, huHi,
    hFirst, hSecond, hThird, hFourth, hFactorsR, hFactors, hCutoffs, ?_⟩
  intro hsHi
  let U := ({p, q, r} : Finset ℕ)
  have hUnion : C ∪ U = insert r (insert q (insert p C)) := by
    ext t
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hUP : U ⊆ P := by
    intro t ht
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hp).1
    · exact (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hr).1
  have hUFar : U ⊆ farCandidates b := by
    intro t ht
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hpFar
    · exact hqFar
    · exact hrFar
  have hBelow : ∀ t ∈ U, t < s := by
    intro t ht
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hpq.trans (hqr.trans hrs)
    · exact hqr.trans hrs
    · exact hrs
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  rw [← hUnion] at hsOut hFactors
  have hsLo : 58922351164924629224 ≤ s := Nat.succ_le_of_lt (hpFloor.trans_lt (hpq.trans (hqr.trans hrs)))
  exact supported_cases_after_far_inserts hP E hm4 he4 hb hCoreP hUP hUFar hsP hsOut
    hBelow hFactors hsLo hsHi

end OMA.Erdos1052Z11FourthExteriorAfterCore45
