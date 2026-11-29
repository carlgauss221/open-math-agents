import Erdos1052Z11SixExteriorBinaryData
import Erdos1052Z11LargestSimplePrime
import Erdos1052Z11TwoExteriorWeights
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactSixExteriorBinary

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (far_fifth_candidate_cases)
open OMA.Erdos1052Z11SixExteriorBinaryData (sixFifthCandidates first_five_binary_cap core_binary_sum)
open OMA.Erdos1052Z11TwoExteriorWeights (two_exterior_weight_cutoff)
open OMA.Erdos1052Z11LargestSimplePrime (largest_simple_prime_of_balance)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 8000000

/-- If there are exactly six exterior primes, the fifth lies in the smaller list,
the last is 1 modulo 4, and the binary valuation is at most 586. -/
theorem exact_six_exterior_binary_with_known_primes {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 6 →
      (∃ u ∈ P, P ⊆ insert u (C ∪ earlierCandidates b ∪ sixFifthCandidates b)) ∧
      padicValNat 2 n ≤ 586 ∧
      ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
        ∃ s ∈ P \ insert r (insert q (insert p C)),
        ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
        ∃ u : ℕ, P \ insert t (insert s (insert r (insert q (insert p C)))) = {u} ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u % 4 = 1 ∧
        t ∈ sixFifthCandidates b ∧
        ((∃ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1) →
          t = 1149339649797187947661 ∨ t = 17520646718308761651703) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 6 → _
  intro hSix
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hst, hsFloor,
    _, _, _, _, _, hFifth, _, htList, hSupply, _⟩ :=
    far_fifth_candidate_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  let D := insert s (insert r (insert q (insert p C)))
  let D' := insert t D
  have hDP : D ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD'P : D' ⊆ P := Finset.insert_subset htP hDP
  have hD'Card : D'.card = C.card + 5 := by
    dsimp only [D', D]
    rw [Finset.card_insert_of_notMem htOut, Finset.card_insert_of_notMem hsOut,
      Finset.card_insert_of_notMem hrOut, Finset.card_insert_of_notMem hqOut, Finset.card_insert_of_notMem hpOut]
  have hCount1 := Finset.card_sdiff_add_card_eq_card hCoreP
  change (P \ C).card + C.card = P.card at hCount1
  have hCount2 := Finset.card_sdiff_add_card_eq_card hD'P
  have hOne : (P \ D').card = 1 := by omega
  obtain ⟨u, hSingle⟩ := Finset.card_eq_one.mp hOne
  have hu : u ∈ P \ D' := by rw [hSingle]; simp
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  have htu : t < u := by
    have huD : u ∈ P \ D := Finset.mem_sdiff.mpr ⟨huP, fun huD => huOut (Finset.mem_insert_of_mem huD)⟩
    exact lt_of_le_of_ne (hFifth u huD) (fun hEq => huOut (Finset.mem_insert.mpr (Or.inl hEq.symm)))
  have hPEq : P = insert u D' := by
    apply Finset.Subset.antisymm _ (Finset.insert_subset huP hD'P)
    intro x hx
    by_cases hxD : x ∈ D'
    · exact Finset.mem_insert_of_mem hxD
    · have hxSingle : x ∈ ({u} : Finset ℕ) := hSingle ▸ Finset.mem_sdiff.mpr ⟨hx, hxD⟩
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hxSingle))
  have hGap := four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
  have hEq : seedRatio (padicValNat 2 n) (n.factorization 11) * (∏ x ∈ D, W x) * W t * W u = 2 := by
    have hBalance := abundance_eq_of_balance hP E
    change seedRatio (padicValNat 2 n) (n.factorization 11) * (∏ x ∈ P, W x) = 2 at hBalance
    rw [hPEq, Finset.prod_insert huOut] at hBalance
    change seedRatio (padicValNat 2 n) (n.factorization 11) * (W u * ∏ x ∈ insert t D, W x) = 2 at hBalance
    rw [Finset.prod_insert (show t ∉ D from htOut)] at hBalance
    convert hBalance using 1
    ac_rfl
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have htCut := two_exterior_weight_cutoff
    (Finset.prod_nonneg (fun x _ => zero_le_one.trans (weight_one x))) hGap hm he htu.le hEq
  have htSmallList : t ∈ sixFifthCandidates b := Finset.mem_filter.mpr ⟨htList, htCut⟩
  have hCoreLt : ∀ b ∈ partners, ∀ x ∈ coreWith2179742219647188991 b, x < fifthCoreFloor b := by
    decide +kernel
  have hUMax (x : ℕ) (hx : x ∈ P) : x ≤ u := by
    rw [hPEq] at hx
    simp only [D', D, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hxCore
    · rfl
    · exact htu.le
    · exact (hst.trans htu).le
    · exact (hrs.trans (hst.trans htu)).le
    · exact (hqr.trans (hrs.trans (hst.trans htu))).le
    · exact ((hpq.trans hqr).trans (hrs.trans (hst.trans htu))).le
    · exact (((hCoreLt b hb x hxCore).trans_le hsFloor).trans (hst.trans htu)).le
  obtain ⟨hu4, huVal⟩ := largest_simple_prime_of_balance hP E hm4 he4 huP hUMax
  let F := ({p, q, r, s} : Finset ℕ)
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hFsub : F ⊆ (earlierCandidates b).filter (· < t) := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hpFar, hpq.trans (hqr.trans (hrs.trans hst))⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hqFar, hqr.trans (hrs.trans hst)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩), hrs.trans hst⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩), hst⟩
  have hpNo : p ∉ ({q, r, s} : Finset ℕ) := by
    simp [hpq.ne, (hpq.trans hqr).ne, (hpq.trans (hqr.trans hrs)).ne]
  have hqNo : q ∉ ({r, s} : Finset ℕ) := by simp [hqr.ne, (hqr.trans hrs).ne]
  have hrNo : r ∉ ({s} : Finset ℕ) := by simp [hrs.ne]
  have hFCard : F.card = 4 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem hpNo, Finset.card_insert_of_notMem hqNo,
      Finset.card_insert_of_notMem hrNo, Finset.card_singleton]
  have hFirstFive := first_five_binary_cap hb htSmallList hFsub hFCard
  let val (x : ℕ) := padicValNat 2 (x + 1)
  have hValProd : (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, val x := by
    simpa only [val, Nat.factorization_def _ Nat.prime_two] using
      (show (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, (x + 1).factorization 2 from
        Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x))
  have hValSplit : (∑ x ∈ P, val x) = (∑ x ∈ C, val x) + (∑ x ∈ F, val x) + val t + val u := by
    rw [hPEq, Finset.sum_insert huOut]
    dsimp only [D', D, F]
    rw [Finset.sum_insert htOut, Finset.sum_insert hsOut, Finset.sum_insert hrOut, Finset.sum_insert hqOut,
      Finset.sum_insert hpOut, Finset.sum_insert hpNo, Finset.sum_insert hqNo, Finset.sum_insert hrNo,
      Finset.sum_singleton]
    ac_rfl
  have hValEq := (exact_of_balance hP E hm4 he4).1
  change (∏ x ∈ P, (x + 1)).factorization 2 = padicValNat 2 n at hValEq
  rw [hValProd, hValSplit] at hValEq
  have hmBound : padicValNat 2 n ≤ 586 := by
    change (∑ x ∈ F, val x) + val t ≤ 206 at hFirstFive
    have hCVal : (∑ x ∈ C, val x) = 379 := core_binary_sum hb
    change val u = 1 at huVal
    omega
  have hEarlier {x : ℕ} (hx : x ∈ F) : x ∈ C ∪ earlierCandidates b ∪ sixFifthCandidates b :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp (hFsub hx)).1)
  have hKnown : ∃ u ∈ P, P ⊆ insert u (C ∪ earlierCandidates b ∪ sixFifthCandidates b) := by
    refine ⟨u, huP, ?_⟩
    intro x hx
    rw [hPEq] at hx
    simp only [D', D, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hxCore
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ htSmallList)
    · exact Finset.mem_insert_of_mem (hEarlier (by simp [F]))
    · exact Finset.mem_insert_of_mem (hEarlier (by simp [F]))
    · exact Finset.mem_insert_of_mem (hEarlier (by simp [F]))
    · exact Finset.mem_insert_of_mem (hEarlier (by simp [F]))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hxCore))
  refine ⟨hKnown, hmBound, p, hp, q, hq, r, hr, s, hs, t, ht, u, hSingle, hpq, hqr, hrs, hst, htu, hu4,
    htSmallList, ?_⟩
  rintro ⟨v, hv, hvDiv⟩
  have checked : ∀ b ∈ partners, ∀ vt ∈ fifthSourcePairs b, vt.2 < 34000000000000000000000 →
      vt.2 = 1149339649797187947661 ∨ vt.2 = 17520646718308761651703 := by
    decide +kernel
  exact checked b hb (v, t) (hSupply v hv hvDiv) htCut

/-- The exact six case gives the binary bound and the smaller fifth list. -/
theorem exact_six_exterior_binary_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 6 →
      padicValNat 2 n ≤ 586 ∧
      ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
        ∃ s ∈ P \ insert r (insert q (insert p C)),
        ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
        ∃ u : ℕ, P \ insert t (insert s (insert r (insert q (insert p C)))) = {u} ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u % 4 = 1 ∧
        t ∈ sixFifthCandidates b ∧
        ((∃ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1) →
          t = 1149339649797187947661 ∨ t = 17520646718308761651703) := by
  dsimp only
  intro hSix
  exact (exact_six_exterior_binary_with_known_primes h hS hm4 he4 hb hCore hAbsent hSix).2

end OMA.Erdos1052Z11ExactSixExteriorBinary
