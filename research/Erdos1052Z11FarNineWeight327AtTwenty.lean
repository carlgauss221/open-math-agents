import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarPrefixAbundanceGate361
import Erdos1052Z11FarPrefixRankCoverage361
import Erdos1052Z11FarPrefixTailCaps361
import Erdos1052Z11FarPrefixWeightCheck327Soundness
import Erdos1052Z11FarPrefixWeightCheck327

namespace OMA.Erdos1052Z11FarNineWeight327AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_prefix_with_minima)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11FarPrefixRankData361
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361 core45_far_prefix_gate361)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11FarPrefixWeightCheck327
  (far_prefix_profile_checked_327 far_prefix_nine_weight_le_327_of_check)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

/-- With six large exteriors, the ordered nine-prime prefix has binary
weight at most 327 by the abundance bounds and the checked last-prime catalogue. -/
theorem core45_far_nine_small_prefix_weight_le_327_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 20 → G.card = 6 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 327 ∧ ∀ p ∈ U, p ∈ farNinePrimeList := by
  intro P T G S hCount hG
  obtain ⟨U, hUS, hCard, hUpper, hCatalog, p, q, r, s, t, u, v, w, y, hUEq, hPair,
    hrList, hsList, htList, huList, hpq, hqr, hrs, hst, htu, huv, hvw, hwy, huHi, _, _,
    hvList, hwList, hyList, hvHi, hwHi, _, hMinima⟩ :=
    core45_far_nine_prefix_with_minima h hS hm4 he4 hb hCore hAbsent
  let xs : List ℕ := [p, q, r, s, t, u, v, w, y]
  let sw (d : ℕ) := padicValNat 2 (d + 1)
  change U = xs.toFinset at hUEq
  have hLen : xs.length = 9 := rfl
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hNodup := hOrder.imp ne_of_lt
  have hXSub : xs.toFinset ⊆ S := hUEq ▸ hUS
  have hPos (d : ℕ) (hd : d ∈ xs) : 0 < d := by
    have hdS := hXSub (List.mem_toFinset.mpr hd)
    exact (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hdS).1).1))).pos
  have hChain : (0 :: xs).IsChain (· < ·) :=
    List.isChain_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨hPos, hOrder⟩)
  obtain ⟨hIndependent, hpHi, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpCandidates, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpList : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hpCandidates, hpHi⟩
  have hRows (i : ℕ) (hi : i < 8) : (xs[i]!, sw xs[i]!) ∈ farPrefixRows361 b (i + 1) := by
    interval_cases i
    · simpa [xs, sw] using far_prefix_row_one_mem_361 hb hpList
    · simpa [xs, sw] using far_prefix_row_two_mem_361 hb hqList hqHi
    · simpa [xs, sw] using far_prefix_row_three_mem_361 hb hrList
    · simpa [xs, sw] using far_prefix_row_four_mem_361 hb hsList
    · simpa [xs, sw] using far_prefix_row_five_mem_361 hb htList (htu.trans huHi)
    · simpa [xs, sw] using far_prefix_row_six_mem_361 hb huList huHi
    · simpa [xs, sw] using far_prefix_row_seven_mem_361 hb hvList hvHi
    · simpa [xs, sw] using far_prefix_row_eight_mem_361 hb hwList hwHi
  have hGates (i : ℕ) (hi : i < 9) :
      farPrefixGate361 (prefixProducts b (xs.take i)) (14 - i) xs[i]! := by
    have hi' : i < xs.length := hLen ▸ hi
    have hTakeLen : (xs.take i).length = i := by
      simp [List.length_take, Nat.min_eq_left hi'.le]
    have hTakeSub : (xs.take i).toFinset ⊆ S := by
      intro d hd
      exact hXSub (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hd)))
    have hNotPrev : xs[i] ∉ (xs.take i).toFinset := by
      intro hz
      obtain ⟨j, hj, hzAt⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
      have hj' : j < i := hTakeLen ▸ hj
      have hjX : j < xs.length := hj'.trans hi'
      have hzAt' : xs[j] = xs[i] := by simpa only [List.getElem_take] using hzAt
      exact (List.pairwise_iff_getElem.mp hOrder j i hjX hi' hj').ne hzAt'
    have hx : xs[i] ∈ S \ (xs.take i).toFinset :=
      Finset.mem_sdiff.mpr ⟨hXSub (List.mem_toFinset.mpr (List.getElem_mem hi')), hNotPrev⟩
    have hMin : ∀ d ∈ S \ (xs.take i).toFinset, xs[i] ≤ d := by
      simpa only [xs] using hMinima i hi
    rw [getElem!_pos xs i hi']
    have hGate := core45_far_prefix_gate361 h hS hm4 he4 hb hCore hCount hG
      (show (xs.take i).Nodup from hNodup.take) (by omega : (xs.take i).length ≤ 8) hTakeSub hx hMin
    simpa only [hTakeLen] using hGate
  have hvCatalog : v ∈ farNinePrimeList := hCatalog v (by rw [hUEq]; simp [xs])
  have hwCatalog : w ∈ farNinePrimeList := hCatalog w (by rw [hUEq]; simp [xs])
  obtain ⟨hTailQ, hTailR, hTailS, hTailT, hTailU, hTailV, hTailW⟩ :=
    far_prefix_tail_caps_361 hb hrList hsList htList huList hqr hrs hst htu huHi
      hvCatalog hwCatalog hyList hvw hwy
  have hSuffix (i : ℕ) (hi : i < 8) :
      ((xs.drop (i + 1)).map sw).sum ≤ farPrefixTailCap361 (i + 1) xs[i]! := by
    interval_cases i
    · rw [hUEq, List.sum_toFinset _ hNodup] at hUpper
      simp [xs] at hUpper
      change ((xs.drop 1).map sw).sum ≤ 528
      simp [xs, sw]
      omega
    · simpa [xs, sw, Nat.add_assoc] using hTailQ
    · simpa [xs, sw, Nat.add_assoc] using hTailR
    · simpa [xs, sw, Nat.add_assoc] using hTailS
    · simpa [xs, sw, Nat.add_assoc] using hTailT
    · simpa [xs, sw, Nat.add_assoc] using hTailU
    · simpa [xs, sw, Nat.add_assoc] using hTailV
    · simpa [xs, sw, Nat.add_assoc] using hTailW
  have hLastCatalogue : xs[8]! ∈ farNinePrimeList := by
    rw [getElem!_pos xs 8 (by omega)]
    exact hyList
  have hW := far_prefix_nine_weight_le_327_of_check (far_prefix_profile_checked_327 hb) hb
    hLen hChain hRows hGates hSuffix hLastCatalogue
  refine ⟨U, hUS, hCard, ?_, hCatalog⟩
  rw [hUEq, List.sum_toFinset _ hNodup]
  exact hW

#print axioms core45_far_nine_small_prefix_weight_le_327_at_twenty

end OMA.Erdos1052Z11FarNineWeight327AtTwenty
