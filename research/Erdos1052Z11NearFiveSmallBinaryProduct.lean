import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11NearFifthCandidateCases
import Erdos1052Z11NearSixteenTwelveWithClose
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFiveSmallBinaryProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose
  (close_prime_bounds close_prime_not_dvd_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

/-- Excluding the close prime and the first five remaining exteriors from
the binary seed leaves at most seven small binary divisors. -/
theorem core45_near_small_binary_support_le_315 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hNo : ∀ {p q r s t : ℕ},
      p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
      r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
      t ∈ nearFifthCandidates b c p q r s → t < 22 * 10 ^ 26 →
      ∀ x ∈ ([p, q, r, s, t] : List ℕ), x.Prime → ¬ x ∣ 2 ^ padicValNat 2 n + 1)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 315 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  change (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 315
  change T.card ≤ 18 at hCount
  have hMany : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCount : S.card ≤ 13 := by omega
  obtain ⟨hcCore, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hcSmall : c ≤ 10 ^ 45 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hcP, hcCore⟩, hcSmall⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
      hpq, hqr, hrs, hst, _, htHi, _⟩ := near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  let U := insert c V
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)
  have hD1 : D ⊆ insert p D := Finset.subset_insert _ _
  have hD2 := hD1.trans (Finset.subset_insert q (insert p D))
  have hD3 := hD2.trans (Finset.subset_insert r (insert q (insert p D)))
  have hD4 := hD3.trans (Finset.subset_insert s (insert r (insert q (insert p D))))
  have hVOuter (x : ℕ) (hx : x ∈ V) : x ∈ P \ D := by
    have hxList := List.mem_toFinset.mp hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hD1 hq
    · exact mem_base_tail hD2 hr
    · exact mem_base_tail hD3 hs
    · exact mem_base_tail hD4 ht
  have htSmall : t ≤ 10 ^ 45 := htHi.le.trans (by decide +kernel)
  have hVSmall (x : ℕ) (hx : x ∈ V) : x ≤ 10 ^ 45 := by
    have hxList := List.mem_toFinset.mp hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl <;> omega
  have hVS : V ⊆ S := by
    intro x hx
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp (hVOuter x hx)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hxP, fun hxCore => hxOut (Finset.mem_insert_of_mem hxCore)⟩, hVSmall x hx⟩
  have hUS : U ⊆ S := Finset.insert_subset hcS hVS
  have hcFresh : c ∉ V := fun hMem =>
    (Finset.mem_sdiff.mp (hVOuter c hMem)).2 (Finset.mem_insert_self _ _)
  have hUCard : U.card = 6 := by
    dsimp only [U]
    rw [Finset.card_insert_of_notMem hcFresh, hVCard]
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hExclude (x : ℕ) (hxU : x ∈ U) : x ∉ Q := by
    intro hxQ
    have hRaw := (Finset.mem_filter.mp hxQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    rcases Finset.mem_insert.mp hxU with rfl | hxV
    · exact (close_prime_not_dvd_even_seed hc hm4 he4).1 hRaw
    · have hxPrime := (hP x (Finset.mem_sdiff.mp (hVOuter x hxV)).1).1
      exact hNo hpList hqList hrList hsList htList htHi x (List.mem_toFinset.mp hxV) hxPrime hRaw
  have hSupport : S ∩ Q ⊆ S \ U := by
    intro x hx
    obtain ⟨hxS, hxQ⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxS, fun hxU => hExclude x hxU hxQ⟩
  have hRemainCard : (S \ U).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hCard := (Finset.card_le_card hSupport).trans hRemainCard
  calc
    _ ≤ ((10 : ℕ) ^ 45) ^ (S ∩ Q).card :=
      Finset.prod_le_pow_card (S ∩ Q) id _ fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    _ ≤ ((10 : ℕ) ^ 45) ^ 7 := Nat.pow_le_pow_right (by decide +kernel) hCard
    _ = 10 ^ 315 := by rw [← pow_mul]

end OMA.Erdos1052Z11NearFiveSmallBinaryProduct
