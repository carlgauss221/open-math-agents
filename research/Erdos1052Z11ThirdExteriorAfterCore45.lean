import Erdos1052Z11FarExteriorCardinality
import Erdos1052Z11ExteriorCapAfterTwoInserts
import Erdos1052Z11ThirdExteriorCaps
import Erdos1052Z11ThirdExteriorCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11FarExteriorCardinality (far_pair_lower_counts)
open OMA.Erdos1052Z11ExteriorCapAfterTwoInserts (least_exterior_after_two_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pure_prod_le)
open OMA.Erdos1052Z11ThirdExteriorCaps (thirdBands third_cap second_data)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates third_candidate_cases)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- The second-prime floor and corresponding upper cutoff for the third exterior prime. -/
def thirdBand (q : ℕ) : ℕ × ℕ :=
  if 300000000000000000000 ≤ q then (300000000000000000000, 2000000000000000000000)
  else if 200000000000000000000 ≤ q then (200000000000000000000, 2300000000000000000000)
  else if 100000000000000000000 ≤ q then (100000000000000000000, 2800000000000000000000)
  else (62331255119565671263, 4000000000000000000000)

private theorem band_mem_and_floor {q : ℕ} (hq : 62331255119565671263 ≤ q) :
    thirdBand q ∈ thirdBands ∧ (thirdBand q).1 ≤ q := by
  unfold thirdBand
  split_ifs <;> exact ⟨by decide, by assumption⟩

private theorem band_bounds (q : ℕ) :
    0 < (thirdBand q).1 ∧ 1149339649797187947662 ≤ (thirdBand q).2 ∧
      (thirdBand q).2 ≤ 4000000000000000000000 := by
  unfold thirdBand
  split_ifs <;> decide

/-- For both initial cores, the enlarged core forces a third exterior prime below the cutoff. -/
theorem third_exterior_lt_of_balance {m e b p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P \ coreWith2179742219647188991 b)
    (hq : q ∈ P \ insert p (coreWith2179742219647188991 b))
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : 62331255119565671263 ≤ q) :
    let C := insert q (insert p (coreWith2179742219647188991 b))
    ∃ r ∈ P \ C, r < (thirdBand q).2 ∧ r < 4000000000000000000000 ∧
      (∀ s ∈ P \ C, r ≤ s) ∧
      (∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 11 → s ∣ r + 1 → s ∈ C) := by
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  obtain ⟨hBand, hqLo⟩ := band_mem_and_floor hqFloor
  obtain ⟨hLo, hPureFloor, hUpper⟩ := band_bounds q
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hCard : (availableCoreFactors (coreWith2179742219647188991 b)).card + 2 ≤ 19 := by
    rw [available_count b hb]
  obtain ⟨r, hr, hrHi, hMin, hFactors⟩ := least_exterior_after_two_insert_lt_of_pure_cap
    hP E hCore hpP hpOut hqP hqOut (by decide) hpFloor hLo hqLo hCard hm he
    ((by decide : 3 ≤ 1149339649797187947662).trans hPureFloor)
    (pure_prod_le hPureFloor) (third_cap hb hBand)
  exact ⟨r, hr, hrHi, hrHi.trans_le hUpper, hMin, hFactors⟩

/-- The third exterior prime has a finite supported list, and a fourth exterior prime exists. -/
theorem far_third_prime_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ thirdCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ r < (thirdBand q).2 ∧ r < 4000000000000000000000 ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ r + 1 → t ∈ insert q (insert p C)) ∧
      ((p ∣ r + 1 ∨ q ∣ r + 1) →
        r = 1149339649797187947661 ∧ (p = 574669824898593973831 ∨ q = 574669824898593973831)) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hp, q, hq, hPair, hFirst, hSecond, hCard, _, _⟩ :=
    far_pair_lower_counts h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hCartesian, hCompatible⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hpList, hqList⟩ := Finset.mem_product.mp hCartesian
  have hpq : p < q := hCompatible.1
  have hFloor : ∀ b ∈ partners, ∀ p ∈ farCandidates b, 58922351164924629223 ≤ p := by
    decide +kernel
  have hpFloor := hFloor b hb p hpList
  obtain ⟨hqFloor, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨r, hr, hrHi, hrUpper, hThird, hFactors⟩ :=
    third_exterior_lt_of_balance hP E hm4 he4 hb hCoreP hp hq hpFloor hqFloor
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hqr : q < r := by
    have hrEarlier : r ∈ P \ insert p C :=
      Finset.mem_sdiff.mpr ⟨hrP, fun h => hrOut (Finset.mem_insert_of_mem h)⟩
    exact lt_of_le_of_ne (hSecond r hrEarlier)
      (fun eq => hrOut (Finset.mem_insert.mpr (Or.inl eq.symm)))
  have hrFloor : 58922351164924629224 ≤ r :=
    (by decide : 58922351164924629224 ≤ 62331255119565671263).trans (hqFloor.trans hqr.le)
  obtain ⟨hrList, hSupplying⟩ := third_candidate_cases hP E hm4 he4 hb hCoreP
    hpList hqFar (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 hrP
    hpq hqr hrOut hFactors hrFloor hrUpper
  let C₃ := insert r (insert q (insert p C))
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hSizeP : (insert p C).card = C.card + 1 := Finset.card_insert_of_notMem hpOut
  have hSizeQ : (insert q (insert p C)).card = (insert p C).card + 1 :=
    Finset.card_insert_of_notMem hqOut
  have hSizeR : C₃.card = (insert q (insert p C)).card + 1 := Finset.card_insert_of_notMem hrOut
  have hC₃ : C₃ ⊆ P := Finset.insert_subset hrP
    (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP))
  have hOriginalSize : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCoreP
  have hOutsideSize : (P \ C₃).card + C₃.card = P.card := Finset.card_sdiff_add_card_eq_card hC₃
  change 4 ≤ (P \ C).card at hCard
  have hOutside : (P \ C₃).Nonempty := Finset.card_pos.mp (by omega)
  let s := (P \ C₃).min' hOutside
  have hs := (P \ C₃).min'_mem hOutside
  have hrs : r < s := by
    obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
    have hsEarlier : s ∈ P \ insert q (insert p C) :=
      Finset.mem_sdiff.mpr ⟨hsP, fun h => hsOut (Finset.mem_insert_of_mem h)⟩
    exact lt_of_le_of_ne (hThird s hsEarlier) (fun eq => hsOut (Finset.mem_insert.mpr (Or.inl eq.symm)))
  exact ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hrUpper,
    hFirst, hSecond, hThird, (fun t ht => (P \ C₃).min'_le t ht), hFactors, hSupplying⟩

end OMA.Erdos1052Z11ThirdExteriorAfterCore45
