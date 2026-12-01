import Erdos1052Z11NearOrderedSmallMinimaAtTwenty
import Erdos1052Z11NearPrefixAbundanceGate488
import Erdos1052Z11NearPrefixRankCoverage488
import Erdos1052Z11NearPrefixHeads488
import Erdos1052Z11NearPrefixWeightCheck457
import Erdos1052Z11NearPrefixWeightCheck457Soundness
import Erdos1052Z11NearShortNinthAndConflict
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenPrefixWeight457

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty (core45_near_ordered_small_minima_at_twenty)
open OMA.Erdos1052Z11NearPrefixAbundanceGate488 (core45_near_prefix_gates488)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixRankData488
open OMA.Erdos1052Z11NearPrefixWeightCheck457
  (near_prefix_profile_checked_457 near_prefix_nine_weight_le_457_of_check)
open OMA.Erdos1052Z11NearShortNinthAndConflict (near_short_ninth_catalog_and_no_conflict)
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- In a close profile with six large exteriors, the close prime and the next
nine ordered exteriors have total binary successor weight at most 457. -/
theorem core45_near_ten_small_prefix_weight_le_457 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 →
      ∃ A : Finset ℕ, A ⊆ S ∧ A.card = 9 ∧ c ∈ A ∧
        (∀ p ∈ A, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        ∃ z ∈ S \ A, (∀ d ∈ T \ A, z ≤ d) ∧
          (∑ p ∈ insert z A, padicValNat 2 (p + 1)) ≤ 457 := by
  intro P T S G hCount hG
  obtain ⟨p,q,r,s,t,u,v,w,z, hOrder,hSub,hMinima, hpList,hqList,hrList,hsList,
    _, _, _, _, _, _, hzHi, htCatalog, huCatalog, hvCatalog, hwCatalog, hCatalog⟩ :=
    core45_near_ordered_small_minima_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
  let xs : List ℕ := [p,q,r,s,t,u,v,w,z]
  let ys := c :: xs
  let sw (x : ℕ) := padicValNat 2 (x + 1)
  let A := (ys.take 9).toFinset
  change ys.Pairwise (· < ·) at hOrder
  change ys.toFinset ⊆ S at hSub
  change ∀ i (hi : i < ys.length), ∀ d ∈ T \ (ys.take i).toFinset, ys[i] ≤ d at hMinima
  have hLen : xs.length = 9 := rfl
  have hNoDup := hOrder.imp ne_of_lt
  have hPos (x : ℕ) (hx : x ∈ xs) : 0 < x := by
    have hxS := hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx))
    exact (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1).1))).pos
  have hChain : (0 :: xs).IsChain (· < ·) :=
    List.isChain_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨hPos, (List.pairwise_cons.mp hOrder).2⟩)
  have hRows (i : ℕ) (hLo : 4 ≤ i) (hHi : i < 8) :
      (xs[i]!, sw xs[i]!) ∈ nearPrefixRows488 (i + 1) := by
    interval_cases i
    · exact near_prefix_row_five_mem_488 htCatalog
    · exact near_prefix_row_six_mem_488 huCatalog
    · exact near_prefix_row_seven_mem_488 hvCatalog
    · exact near_prefix_row_eight_mem_488 hwCatalog
  have hzS : z ∈ S := hSub (by simp [ys, xs])
  have hLastWeight : padicValNat 2 (xs[8]! + 1) ≤ 125 := by
    change sw z ≤ 125
    exact binary_weight_le_of_bound hzHi (by decide +kernel : (5000001 : ℕ) * 10 ^ 31 < 2 ^ 126)
  have hGates := core45_near_prefix_gates488 (c := c) (xs := xs) h hS hm4 he4 hb hCore
    hCount hG hOrder hSub hMinima
  obtain ⟨hLastCatalogue, hNoConflict⟩ := near_short_ninth_catalog_and_no_conflict
    h hS hm4 he4 hb hCore hc hOrder hSub hMinima hpList hCatalog
  have hWeight := near_prefix_nine_weight_le_457_of_check (xs := xs)
    (near_prefix_profile_checked_457 hb hc) hb hc hLen hChain
    (near_prefix_head_first_mem_488 hpList) (near_prefix_head_second_mem_488 hqList)
    (near_prefix_head_at_second_mem_488 hb hc hrList hsList) hRows hGates hLastWeight
    hLastCatalogue hNoConflict
  have hAS : A ⊆ S := fun x hx => hSub (List.mem_toFinset.mpr
    (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  have hACard : A.card = 9 := (List.toFinset_card_of_nodup hNoDup.take).trans rfl
  have hcA : c ∈ A := by simp [A, ys, xs]
  have hLast : ys = ys.take 9 ++ [z] := rfl
  have hLastOut : z ∉ A := by
    intro hzA
    have hSplit : (ys.take 9 ++ [z]).Pairwise (· < ·) := hLast ▸ hOrder
    have hLt := (List.pairwise_append.mp hSplit).2.2 z (List.mem_toFinset.mp hzA) z (by simp)
    exact (lt_irrefl z) hLt
  have hU : insert z A = ys.toFinset := by
    ext x
    simp [A, ys, xs, or_comm, or_left_comm]
  refine ⟨A, hAS, hACard, hcA, hCatalog, z, Finset.mem_sdiff.mpr ⟨hzS, hLastOut⟩, ?_, ?_⟩
  · exact hMinima 9 (show 9 < 10 by decide)
  · rw [hU, List.sum_toFinset _ hNoDup]
    exact hWeight

#print axioms core45_near_ten_small_prefix_weight_le_457

end OMA.Erdos1052Z11NearTenPrefixWeight457
