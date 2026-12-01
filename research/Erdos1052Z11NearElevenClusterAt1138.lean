import Erdos1052Z11NearBinaryIndexAt1138
import Erdos1052Z11Core45SophieCofactorLinkCutoff
import Erdos1052Z11Core45LowElevenThreeNonseeds
import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11LowElevenBinaryClusterObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenClusterAt1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearBinaryIndexAt1138
  (nearBinaryHalvesAt1138 core45_near_binary_half_mem_at_1138
    core45_near_six_large_small_weight_le_1019_at_1138)
open OMA.Erdos1052Z11Core45SophieCofactorLinkCutoff (core45_binary_link_weight_le_of_two_large_early_blocks)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_three_nonseed_remaining_supplier_cases)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_topology_of_isolated_eleven_link)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45ElevenSuccessorAt1138
  (core45_eleven_cofactor_at_1138 core45_eleven_successor_weight_lt_1961_at_1138)
open OMA.Erdos1052Z11ElevenSuccessorPairAt1138 (core45_eleven_two_direct_successors_weight_lt_2947_at_1138)
open OMA.Erdos1052Z11ElevenSuccessorChainAt1138 (eleven_seed_successor_chain_impossible_1138)
open OMA.Erdos1052Z11LowElevenBinaryClusterObstruction (binary_cluster_impossible_at_3985)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

private theorem near_early_index_data {s : ℕ} (hs : s ∈ nearBinaryHalvesAt1138) :
    s ∈ ({2557,2591,2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) ∧
      s ≠ 3041 ∧ s ∈ nearEighteenBinaryHalfIndices ∧ s ≤ 3251 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : nearBinaryHalvesAt1138.all
    (fun t => decide
      (t ∈ ({2557,2591,2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) ∧
        t ≠ 3041 ∧ t ∈ nearEighteenBinaryHalfIndices ∧ t ≤ 3251)) = true) s hs)

private theorem near_cluster_index_cases {s : ℕ} (hs : s ∈ nearBinaryHalvesAt1138) (hHi : s ≤ 2891) :
    s = 2657 ∨ s = 2659 := by
  have hChecked : nearBinaryHalvesAt1138.filter (fun t => decide (t ≤ 2891)) = [2657,2659] := by decide
  have hMem : s ∈ nearBinaryHalvesAt1138.filter (fun t => decide (t ≤ 2891)) :=
    List.mem_filter.mpr ⟨hs, decide_eq_true hHi⟩
  rwa [hChecked, List.mem_cons, List.mem_singleton] at hMem

/-- With a second nonseed supplied in the eleven cluster, the third nonseed
has a binary supplier. The small weight budget leaves only 2657 and 2659. -/
theorem core45_near_eleven_cluster_pair_topology_at_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → e = 1138 →
      ∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 → ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
      (m / 2 = 2657 ∨ m / 2 = 2659) ∧
        ∃ x ∈ N, ∃ a ∈ B, x ≠ r ∧ x ≠ q ∧ N = {r, q, x} ∧
          x + 1 ≤ a ∧ x ∣ a + 1 ∧ padicValNat 2 (x + 1) ≤ m / 4 - 15 := by
  intro P T G m e B E N hCount hG he y hyE r hrN hrDvd q hqN hqr hLink
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  obtain ⟨hB, hE, hN, _⟩ := core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore
    hCount hG (show 1138 ≤ e by omega) (show e < 1198 by omega)
  have hW : (∑ p ∈ S, w p) ≤ 1019 :=
    core45_near_six_large_small_weight_le_1019_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hsMem := core45_near_binary_half_mem_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hEarly := near_early_index_data hsMem
  have hsLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hSum : m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 :=
    core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  obtain ⟨_, _, _, hyCap⟩ := core45_eleven_cofactor_at_1138 h hS hm4 he4 hb hCore he hE y hyE
  rcases core45_three_nonseed_remaining_supplier_cases h hS hm4 he4 hb hCore
      hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink with hSmall |
      ⟨x, hxN, a, haB, hxr, hxq, hTriple, hxa, hxDvd, _, _⟩
  · change (∑ p ∈ N, w p) ≤ 3866 + 3 at hSmall
    omega
  · have hxW : w x ≤ m / 4 - 15 := core45_binary_link_weight_le_of_two_large_early_blocks
      h hS hm4 he4 hb hCore hCount hG hB hEarly.1 hEarly.2.1 a haB x (Finset.mem_of_mem_filter _ hxN) hxDvd
    change N = {r, q, x} at hTriple
    refine ⟨?_, ⟨x, hxN, a, haB, hxr, hxq, hTriple, hxa, hxDvd, hxW⟩⟩
    obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
    have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hNP (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 :=
      hP p (hGP (Finset.mem_of_mem_filter _ hp))
    have hPair : w r + w q < 2953 := by
      rcases hLink with hDirect | hChain
      · exact (core45_eleven_two_direct_successors_weight_lt_2947_at_1138
          h hS hm4 he4 hb hCore he hE y hyE (hNP r hrN).1 (hNP q hqN).1
          hqr.symm hrDvd hDirect).trans_le (by decide)
      · by_contra! hHeavy
        have hyDvd : y ∣ (1 + 11 ^ 1138) / 122 := by
          have hyY : y ∣ (1 + 11 ^ e) / 122 := (Finset.mem_filter.mp hyE).2
          rw [he] at hyY
          exact hyY
        have hyPos := (hP y (hGP (Finset.mem_of_mem_filter _ hyE))).1.pos
        exact eleven_seed_successor_chain_impossible_1138 hHeavy hyPos hyDvd (hNP r hrN).1.pos
          ((hNP q hqN).1.odd_of_ne_two (hNP q hqN).2) hrDvd hChain
          pow_padicValNat_dvd pow_padicValNat_dvd
    have hrFresh : r ∉ ({q, x} : Finset ℕ) := by simp [hqr.symm, hxr.symm]
    rw [hTriple, Finset.sum_insert hrFresh, Finset.sum_pair hxq.symm] at hSum
    exact near_cluster_index_cases hsMem (by omega)

/-- At half-index at least 2897 each large seed factor supplies exactly one
large nonseed. The eleven successor has the displayed binary weight floor. -/
theorem core45_near_eleven_large_links_at_1138_of_half_ge_2897 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → e = 1138 → 2897 ≤ m / 2 →
      ∃ y ∈ E, ∃ r ∈ N, ∃ p ∈ N, ∃ q ∈ N, ∃ a ∈ B, ∃ d ∈ B,
        B = {a,d} ∧ N = {r,p,q} ∧ a ≠ d ∧
        r ∣ y + 1 ∧ p ∣ a + 1 ∧ q ∣ d + 1 ∧ m / 2 - 1370 ≤ padicValNat 2 (r + 1) ∧
        (∀ v ∈ G, ∀ u ∈ G, v ∣ u + 1 →
          (v = r ∧ u = y) ∨ (v = p ∧ u = a) ∨ (v = q ∧ u = d)) := by
  intro P T G m e B E N hCount hG he hsFloor
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  let k := m / 4
  change m % 4 = 2 at hm4
  change 2897 ≤ s at hsFloor
  have hsRel : m = 2 * s ∧ s = 2 * k + 1 := by dsimp only [s,k]; omega
  have hkLo : 1448 ≤ k := by omega
  obtain ⟨hB, hE, hN, _⟩ := core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore
    hCount hG (show 1138 ≤ e by omega) (show e < 1198 by omega)
  obtain ⟨y, hyE, r, hrN, hrDvd⟩ := (core45_six_large_three_nonseed_requires_eleven_link
    h hS hm4 he4 hb hCore hCount hG hB hE hN).1
  change y ∈ E at hyE
  change r ∈ N at hrN
  have hOnly (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) : ¬ (q ∣ y + 1 ∨ q ∣ r + 1) := by
    intro hLink
    have hCases := (core45_near_eleven_cluster_pair_topology_at_1138 h hS hm4 he4 hb hCore
      hc hcD hCount hG he y hyE r hrN hrDvd q hq hqr hLink).1
    change s = 2657 ∨ s = 2659 at hCases
    omega
  obtain ⟨_, p, q, hpq, hRest, hShape⟩ := core45_remaining_nonseed_topology_of_isolated_eleven_link
    h hS hm4 he4 hb hCore hE hN y hyE r hrN hOnly
  change N.erase r = {p,q} at hRest
  have hpN : p ∈ N := Finset.mem_of_mem_erase (hRest.symm ▸ Finset.mem_insert_self _ _)
  have hqN : q ∈ N :=
    Finset.mem_of_mem_erase (hRest.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hTriple : N = {r,p,q} := by rw [← hRest, Finset.insert_erase hrN]
  have hW : (∑ x ∈ S, w x) ≤ 1019 :=
    core45_near_six_large_small_weight_le_1019_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hSum : m = (∑ x ∈ S, w x) + (∑ x ∈ N, w x) + 382 :=
    core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  rw [← Finset.sum_erase_add N w hrN, hRest, Finset.sum_pair hpq] at hSum
  have hrW : w r < 1961 :=
    core45_eleven_successor_weight_lt_1961_at_1138 h hS hm4 he4 hb hCore he hE y hyE hrDvd
  have hCombined : 3 * k ≤ w p + w q + 1913 := by omega
  have hsMem := core45_near_binary_half_mem_at_1138 h hS hm4 he4 hb hCore hc hcD hCount hG he
  have hEarly := near_early_index_data hsMem
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPG (x : ℕ) (hx : x ∈ G) : x.Prime ∧ x ≠ 2 := hP x (hGP hx)
  have hpPrime := hPG p (Finset.mem_of_mem_filter _ hpN)
  have hqPrime := hPG q (Finset.mem_of_mem_filter _ hqN)
  have hBin (v x : ℕ) (hv : v ∈ B) (hx : x ∈ N) (hDiv : x ∣ v + 1) : w x ≤ k - 15 :=
    core45_binary_link_weight_le_of_two_large_early_blocks h hS hm4 he4 hb hCore
      hCount hG hB hEarly.1 hEarly.2.1 v hv x (Finset.mem_of_mem_filter _ hx) hDiv
  have hObstruct (a : ℕ) (haB : a ∈ B) (hpDvd : p ∣ a + 1)
      (hAlt : (q ∣ a + 1 ∧ 701 ≤ w p ∧ 701 ≤ w q) ∨ q ∣ p + 1) : False := by
    have haRaw : a ∣ 2 ^ (2 * s) + 1 := by
      rw [← hsRel.1]
      exact (Finset.mem_filter.mp haB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨haPrime, haTwo⟩ := hPG a (Finset.mem_of_mem_filter _ haB)
    exact binary_cluster_impossible_at_3985 hEarly.2.2.1 (hEarly.2.2.2.trans (by decide))
      hsRel.2 (by omega) haPrime haTwo hpPrime.1 hpPrime.2 hqPrime.1 hqPrime.2
      hpq haRaw hCombined pow_padicValNat_dvd pow_padicValNat_dvd hpDvd hAlt
  obtain ⟨a, haB, d, hdB, had, hpDvd, hqDvd⟩ :
      ∃ a ∈ B, ∃ d ∈ B, a ≠ d ∧ p ∣ a + 1 ∧ q ∣ d + 1 := by
    rcases hShape with ⟨a, ha, d, hd, hpDvd, hqDvd⟩ | ⟨a, ha, hpDvd, hqDvd⟩
    · by_cases haEq : a = d
      · subst d
        have hpWeight := hBin a p ha hpN hpDvd
        have hqWeight := hBin a q ha hqN hqDvd
        exact (hObstruct a ha hpDvd (Or.inl ⟨hqDvd, by omega, by omega⟩)).elim
      · exact ⟨a, ha, d, hd, haEq, hpDvd, hqDvd⟩
    · exact (hObstruct a ha hpDvd (Or.inr hqDvd)).elim
  change B.card = 2 at hB
  have hBinary : B = {a,d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hdB)
    · rw [Finset.card_pair had, hB]
  have hpW := hBin a p haB hpN hpDvd
  have hqW := hBin d q hdB hqN hqDvd
  have hrLo : s - 1370 ≤ w r := by omega
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoElevenSeed⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hSource {v u z : ℕ} (hv : v ∈ G) (hu : u ∈ G) (hz : z ∈ G)
      (hd : v ∣ u + 1) (hd' : v ∣ z + 1) : u = z := by
    have hvP := hGP hv
    obtain ⟨hvPrime, hvTwo⟩ := hP v hvP
    exact hUnique v hvPrime hvTwo (Finset.mem_filter.mp hvP).2 u (hGP hu) z (hGP hz) hd hd'
  have hIntoN {v u : ℕ} (hv : v ∈ G) (hu : u ∈ G) (hd : v ∣ u + 1) : v ∈ N := by
    have hvP := hGP hv
    obtain ⟨hvPrime, hvTwo⟩ := hP v hvP
    have hvEleven := (Finset.mem_filter.mp hvP).2
    exact Finset.mem_filter.mpr ⟨hv,
      fun hBin => hNoBinary v hvPrime hvTwo hvEleven hBin u (hGP hu) hd,
      fun hEl => hNoElevenSeed v hvPrime hvTwo hvEleven hEl u (hGP hu) hd⟩
  refine ⟨y, hyE, r, hrN, p, hpN, q, hqN, a, haB, d, hdB,
    hBinary, hTriple, had, hrDvd, hpDvd, hqDvd, hrLo, ?_⟩
  intro v hv u hu hd
  have hvN := hIntoN hv hu hd
  rw [hTriple] at hvN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
  rcases hvN with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, hSource hv hu (Finset.mem_of_mem_filter _ hyE) hd hrDvd⟩
  · exact Or.inr (Or.inl ⟨rfl, hSource hv hu (Finset.mem_of_mem_filter _ haB) hd hpDvd⟩)
  · exact Or.inr (Or.inr ⟨rfl, hSource hv hu (Finset.mem_of_mem_filter _ hdB) hd hqDvd⟩)

#print axioms core45_near_eleven_cluster_pair_topology_at_1138
#print axioms core45_near_eleven_large_links_at_1138_of_half_ge_2897

end OMA.Erdos1052Z11NearElevenClusterAt1138
