import Erdos1052Z11Core45FiveLargeSeedWeight
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11SuccessorClusterWeight

namespace OMA.Erdos1052Z11Core45LowElevenThreeNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1500

/-- When two large nonseeds reach the unique large eleven factor, the
third either joins the same cluster or has a direct binary supplier. -/
theorem core45_three_nonseed_remaining_supplier_cases {n b L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    E.card = 1 → N.card = 3 →
      ∀ y ∈ E, y + 1 ≤ 2 ^ L → ∀ r ∈ N, r ∣ y + 1 →
        ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
          (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ L + 3 ∨
          ∃ s ∈ N, ∃ p ∈ B, s ≠ r ∧ s ≠ q ∧ N = {r, q, s} ∧
            s + 1 ≤ p ∧ s ∣ p + 1 ∧ padicValNat 2 (s + 1) ≤ m / 4 + 5 ∧
            (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ m / 4 + L + 7 := by
  intro P T G m e B E N hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  have hmLo : 5314 ≤ m := by
    have hs := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    change 2657 ≤ m / 2 at hs
    omega
  obtain ⟨hPrimeG, hNext, _, _⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPart, _, _, hEN⟩ :=
    large_seed_support_partition (fun p hp => (hPrimeG p hp).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPart
  have hEOne : E = {y} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hE
    rw [hz] at hyE
    rwa [Finset.mem_singleton.mp hyE]
  have hyNotN : y ∉ N := fun hyN => Finset.disjoint_left.mp hEN hyE hyN
  let C : Finset ℕ := {r, q}
  have hrC : r ∈ C := Finset.mem_insert_self _ _
  have hCN : C ⊆ N := by
    intro p hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hrN
    · exact hqN
  have hCCard : C.card = 2 := Finset.card_pair hqr.symm
  have hRem : (N \ C).card = 1 := by rw [Finset.card_sdiff_of_subset hCN, hN, hCCard]
  obtain ⟨s, hSingle⟩ := Finset.card_eq_one.mp hRem
  have hsRem : s ∈ N \ C := hSingle.symm ▸ Finset.mem_singleton_self s
  obtain ⟨hsN, hsNotC⟩ := Finset.mem_sdiff.mp hsRem
  have hNFull : N = C ∪ {s} := by
    rw [← hSingle, Finset.union_sdiff_of_subset hCN]
  have hSupply {V : Finset ℕ} (hrV : r ∈ V) (p : ℕ)
      (hp : p ∈ C) : ∃ z ∈ insert y V, p ∣ z + 1 := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨y, Finset.mem_insert_self _ _, hrDvd⟩
    · rcases hLink with hDirect | hChain
      · exact ⟨y, Finset.mem_insert_self _ _, hDirect⟩
      · exact ⟨r, Finset.mem_insert_of_mem hrV, hChain⟩
  have hCluster {V : Finset ℕ} (hVN : V ⊆ N)
      (hLinks : ∀ p ∈ V, ∃ z ∈ insert y V, p ∣ z + 1) : (∑ p ∈ V, w p) ≤ L + V.card :=
    successor_cluster_weight_le
      (fun p hp => (hPrimeG p (hNG (hVN hp))).1)
      (fun p hp => (hPrimeG p (hNG (hVN hp))).1.odd_of_ne_two (hPrimeG p (hNG (hVN hp))).2)
      (fun hyV => hyNotN (hVN hyV)) hLinks hyCap
  obtain ⟨z, hzG, hsz, hszDvd⟩ := hNext s hsN
  change z ∈ G at hzG
  rcases Finset.mem_union.mp (hPart ▸ hzG) with hzSeed | hzN
  · rcases Finset.mem_union.mp hzSeed with hzB | hzE
    · have hB : z ∣ 2 ^ m + 1 :=
        (Finset.mem_filter.mp hzB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
      have hsW : w s ≤ m / 4 + 5 := by
        by_contra! hsHeavy
        change m / 4 + 5 < padicValNat 2 (s + 1) at hsHeavy
        exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
          (hPrimeG s (hNG hsN)).1.pos (hPrimeG z hzG).1 hszDvd (by omega) hB
      have hPairW := hCluster hCN (hSupply hrC)
      have hTotal : (∑ p ∈ N, w p) ≤ m / 4 + L + 7 := by
        rw [hNFull, Finset.sum_union (by simpa using hsNotC : Disjoint C {s}), Finset.sum_singleton]
        omega
      have hsNotR : s ≠ r := fun heq => hsNotC (heq.symm ▸ hrC)
      have hqC : q ∈ C := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hsNotQ : s ≠ q := fun heq => hsNotC (heq.symm ▸ hqC)
      have hTriple : N = {r, q, s} := by
        rw [hNFull]
        ext p
        simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
      exact Or.inr ⟨s, hsN, z, hzB, hsNotR, hsNotQ, hTriple, hsz, hszDvd, hsW, hTotal⟩
    · have hzy : z = y := by simpa [hEOne] using hzE
      subst z
      have hWhole := hCluster (V := N) le_rfl (fun p hp => by
        rw [hNFull] at hp
        rcases Finset.mem_union.mp hp with hpC | hpS
        · exact hSupply hrN p hpC
        · exact ⟨y, Finset.mem_insert_self _ _, (Finset.mem_singleton.mp hpS).symm ▸ hszDvd⟩)
      exact Or.inl (by simpa only [hN] using hWhole)
  · have hWhole := hCluster (V := N) le_rfl (fun p hp => by
      rw [hNFull] at hp
      rcases Finset.mem_union.mp hp with hpC | hpS
      · exact hSupply hrN p hpC
      · exact ⟨z, Finset.mem_insert_of_mem hzN, (Finset.mem_singleton.mp hpS).symm ▸ hszDvd⟩)
    exact Or.inl (by simpa only [hN] using hWhole)

/-- Two nonseeds in the eleven cluster leave at most one with a binary supplier. -/
theorem core45_three_nonseed_weight_of_two_in_eleven_cluster {n b L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    E.card = 1 → N.card = 3 →
      ∀ y ∈ E, y + 1 ≤ 2 ^ L → ∀ r ∈ N, r ∣ y + 1 →
        ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
          (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ m / 4 + L + 7 := by
  intro P T G m e E N hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink
  rcases core45_three_nonseed_remaining_supplier_cases h hS hm4 he4 hb hCore
    hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink with hSmall | ⟨_, _, _, _, _, _, _, _, _, _, hBound⟩
  · exact hSmall.trans (by omega)
  · exact hBound

/-- With three large nonseeds and a unique large eleven factor, an eleven
exponent at most 386 allows at most one large nonseed in its successor cluster. -/
theorem core45_low_eleven_only_one_nonseed_in_cluster {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 3 → e ≤ 386 →
      ∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 →
        ∀ q ∈ N, q ≠ r → ¬ (q ∣ y + 1 ∨ q ∣ r + 1) := by
  intro P T G m e E N hCount hG hE hN he y hyE r hrN hrDvd q hqN hqr hLink
  let Y := (1 + 11 ^ e) / 122
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5314 ≤ m := by
    have hs := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    change 2657 ≤ m / 2 at hs
    omega
  obtain ⟨hUCard, hVal⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card at hUCard
  change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
    ∑ p ∈ N, w p at hVal
  have hBudget : m ≤ 2482 + ∑ p ∈ N, w p := by omega
  have hyCap : y + 1 ≤ (2 : ℕ) ^ 1329 := by
    have hePos : 2 ≤ e := by omega
    have hPowLo : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) hePos
    have hYPos : 0 < Y := Nat.div_pos (by omega) (by decide)
    have hyY : y ≤ Y := Nat.le_of_dvd hYPos (Finset.mem_filter.mp hyE).2
    have hYCap : Y ≤ (1 + (11 : ℕ) ^ 386) / 122 :=
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) _)
    exact (Nat.add_le_add_right (hyY.trans hYCap) 1).trans (by decide +kernel)
  have hWeight := core45_three_nonseed_weight_of_two_in_eleven_cluster h hS hm4 he4 hb hCore
    hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink
  change (∑ p ∈ N, w p) ≤ m / 4 + 1329 + 7 at hWeight
  omega

#print axioms core45_three_nonseed_remaining_supplier_cases
#print axioms core45_three_nonseed_weight_of_two_in_eleven_cluster
#print axioms core45_low_eleven_only_one_nonseed_in_cluster

end OMA.Erdos1052Z11Core45LowElevenThreeNonseeds
