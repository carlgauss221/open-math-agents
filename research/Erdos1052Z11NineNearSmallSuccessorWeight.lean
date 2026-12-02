import Erdos1052Z11NearExcludeTenLargeAtTwenty
import Erdos1052Z11NearEightLargeActualNinth
import Erdos1052Z11NearPrefixRankWeightBoundsFiveAndSix
import Erdos1052Z11SmallSuccessorWeight141
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineNearSmallSuccessorWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_near_twenty_effective_tail_cap)
open OMA.Erdos1052Z11NearEightLargeActualNinth (core45_near_actual_ninth_of_tail_cap)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList nearNinePrimeTree)
open OMA.Erdos1052Z11NearExactTenEarlyThresholds (near_exact_ten_early_thresholds_sharp)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11SmallSuccessorWeight141 (small_successor_weight_le_141)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private weightCheck weight_le_of_check from Erdos1052Z11NearPrefixRankWeightBoundsFiveAndSix
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1000

private def catalogWeightCap (p : ℕ) : ℕ :=
  if p < 1063 * 10 ^ 20 then 58
  else if p < 1891 * 10 ^ 23 then 70
  else if p < 481 * 10 ^ 26 then 89
  else if p < 201 * 10 ^ 29 then 91
  else 117

private def catalogWeightCheck (p : ℕ) : Bool := weightCheck (catalogWeightCap p) p

private theorem checked_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : left.toList.all catalogWeightCheck = true)
    (hRight : right.toList.all catalogWeightCheck = true) :
    (CoreTree.branch size pivot left right).toList.all catalogWeightCheck = true := by
  simp only [CoreTree.toList, List.all_append, hLeft, hRight, Bool.true_and]

private theorem part1_checked :
    nearNinePrimeTreePart1.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part2_checked :
    nearNinePrimeTreePart2.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part3_checked :
    nearNinePrimeTreePart3.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part4_checked :
    nearNinePrimeTreePart4.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part5_checked :
    nearNinePrimeTreePart5.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part6_checked :
    nearNinePrimeTreePart6.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part7_checked :
    nearNinePrimeTreePart7.toList.all catalogWeightCheck = true := by decide +kernel
private theorem part8_checked :
    nearNinePrimeTreePart8.toList.all catalogWeightCheck = true := by decide +kernel

private theorem catalog_checked : nearNinePrimeList.all catalogWeightCheck = true :=
  @checked_branch 7150 52976280099104918601852716301048997 _ _
    (@checked_branch 3575 155584290694644343131942246416383 _ _
      (@checked_branch 1787 555744822012244173745307767807 _ _ part1_checked part2_checked)
      (@checked_branch 1788 3919552781254213051187031355534927 _ _ part3_checked part4_checked))
    (@checked_branch 3575 2759365161742270170970266233944408063 _ _
      (@checked_branch 1787 439898402831351004766838391299663251 _ _ part5_checked part6_checked)
      (@checked_branch 1788 12820296468332833691689467445196020543 _ _ part7_checked part8_checked))

private theorem close_weight_le_30 {a : ℕ} (ha : a ∈ closePrimes) :
    padicValNat 2 (a + 1) ≤ 30 :=
  weight_le_of_check ((by decide +kernel : ∀ p ∈ closePrimes, weightCheck 30 p = true) a ha)

private theorem weight_of_catalog {a : ℕ} (ha : a ∈ closePrimes ∨ a ∈ nearNinePrimeList) :
    let W := padicValNat 2 (a + 1)
    (a < 1063 * 10 ^ 20 → W ≤ 58) ∧
    (a < 1891 * 10 ^ 23 → W ≤ 70) ∧
    (a < 481 * 10 ^ 26 → W ≤ 89) ∧
    (a < 201 * 10 ^ 29 → W ≤ 91) ∧ W ≤ 117 := by
  have hWeight : padicValNat 2 (a + 1) ≤ catalogWeightCap a := by
    rcases ha with hClose | hCatalog
    · have hCap : 30 ≤ catalogWeightCap a := by
        unfold catalogWeightCap
        split_ifs <;> omega
      exact (close_weight_le_30 hClose).trans hCap
    · exact weight_le_of_check (List.all_eq_true.mp catalog_checked a hCatalog)
  unfold catalogWeightCap at hWeight
  split_ifs at hWeight <;> omega

/-- The close prime and its nine catalogued successors leave at most one
additional small exterior prime in the nine-large profile. -/
theorem core45_near_nine_small_successor_weight_le_873 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 873 := by
  intro P T S G hCount hNine
  let weight (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨hDP, hTail⟩ := core45_near_twenty_effective_tail_cap h hS hb hCore hc hcD hCount hNine.ge
  obtain ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,_,_,_,_,_,_,_,huHi,hwHi,_,_,
    hUT,hUCard,_,hShort,hUCatalog,_⟩ :=
    core45_near_actual_ninth_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  change U ⊆ T at hUT
  change U.card = 10 at hUCard
  change ∀ a ∈ U, a < 10 ^ 39 at hShort
  change ∀ a ∈ U, a ∈ closePrimes ∨ a ∈ nearNinePrimeList at hUCatalog
  have hUS : U ⊆ S := fun a ha => Finset.mem_filter.mpr
    ⟨hUT ha, (hShort a ha).le.trans (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45)⟩
  have hT2 := (near_exact_ten_early_thresholds_sharp hb hc hCat.first hCat.second).2.2
  have hT4 := (near_fifth_threshold_bounds hb hc hCat.first hCat.second hCat.third hCat.fourth).2.2.2
  have hrHi : r < 1063 * 10 ^ 20 :=
    (hCat.thirdCut.trans_le (remaining_count_cutoff_mono (k := 9) hT2)).trans
      (by decide : 9 * (118 * 10 ^ 20 + 2) + 1 < 1063 * 10 ^ 20)
  have htHi : t < 1891 * 10 ^ 23 :=
    (hCat.fifthCut.trans_le (remaining_count_cutoff_mono (k := 7) hT4)).trans
      (by decide : 7 * (27 * 10 ^ 24 + 2) + 1 < 1891 * 10 ^ 23)
  have hRanks : p < r ∧ q < r ∧ s < t ∧ v < w := by
    simp at hOrder
    omega
  have hcW := close_weight_le_30 hc
  have hpW := (weight_of_catalog (hUCatalog p (by simp [U]))).1 (hRanks.1.trans hrHi)
  have hqW := (weight_of_catalog (hUCatalog q (by simp [U]))).1 (hRanks.2.1.trans hrHi)
  have hrW := (weight_of_catalog (hUCatalog r (by simp [U]))).1 hrHi
  have hsW := (weight_of_catalog (hUCatalog s (by simp [U]))).2.1 (hRanks.2.2.1.trans htHi)
  have htW := (weight_of_catalog (hUCatalog t (by simp [U]))).2.1 htHi
  have huW := (weight_of_catalog (hUCatalog u (by simp [U]))).2.2.1 huHi
  have hvW := (weight_of_catalog (hUCatalog v (by simp [U]))).2.2.2.1 (hRanks.2.2.2.trans hwHi)
  have hwW := (weight_of_catalog (hUCatalog w (by simp [U]))).2.2.2.1 hwHi
  have hzW := (weight_of_catalog (hUCatalog z (by simp [U]))).2.2.2.2
  have hNotClose : c ∉ ([p,q,r,s,t,u,v,w,z] : List ℕ) :=
    fun ha => (Finset.mem_sdiff.mp (hOuter c ha)).2 (Finset.mem_insert_self _ _)
  have hDistinct : ([c,p,q,r,s,t,u,v,w,z] : List ℕ).Nodup :=
    List.nodup_cons.mpr ⟨hNotClose, hOrder.imp ne_of_lt⟩
  have hPrefix : (∑ a ∈ U, weight a) ≤ 732 := by
    rw [show U = ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset from rfl, List.sum_toFinset _ hDistinct]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, weight]
    omega
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using Finset.card_filter_add_card_filter_not (s := T)
      (fun a => a ≤ (10 : ℕ) ^ 45)
  have hRestCard : (S \ U).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hRest : (∑ a ∈ S \ U, weight a) ≤ 141 := calc
    _ ≤ ∑ _a ∈ S \ U, 141 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haT, haHi⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1
      have haP := (Finset.mem_sdiff.mp haT).1
      have haPrime := Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ haP))
      exact small_successor_weight_le_141 haPrime (core45_exterior_mod_three h hS hm4 hb hCore a haT)
        haHi
    _ = (S \ U).card * 141 := by simp
    _ ≤ 141 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 141 hRestCard
  change (∑ a ∈ S, weight a) ≤ 873
  calc
    _ = (∑ a ∈ S \ U, weight a) + ∑ a ∈ U, weight a := (Finset.sum_sdiff hUS).symm
    _ ≤ 873 := Nat.add_le_add hRest hPrefix

#print axioms core45_near_nine_small_successor_weight_le_873

end OMA.Erdos1052Z11NineNearSmallSuccessorWeight
