import Erdos1052Z11ThreeNonseedSupplierCasesAtTwenty

namespace OMA.Erdos1052Z11SingleBinarySupplierClustersAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ThreeNonseedSupplierCasesAtTwenty (core45_three_nonseed_supplier_cases_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

private theorem clusters_of_three {N B : Finset ℕ} {r s t p y q : ℕ}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hTriple : N = {r, s, t}) (hPair : B = {p, q})
    (hFree : ∀ v ∈ N, ¬ v ∣ q + 1)
    (hrDvd : r ∣ p + 1) (hsDvd : s ∣ y + 1)
    (htDvd : (∃ v ∈ B, t + 1 ≤ v ∧ t ∣ v + 1) ∨
      (t + 1 ≤ r ∧ t ∣ r + 1) ∨ (t + 1 ≤ y ∧ t ∣ y + 1) ∨
      (t + 1 ≤ s ∧ t ∣ s + 1)) :
    ∃ C K : Finset ℕ, Disjoint C K ∧ C ∪ K = N ∧ C.card ≤ 2 ∧ K.card ≤ 2 ∧
      (∀ u ∈ C, ∃ v ∈ insert p C, u ∣ v + 1) ∧
      (∀ u ∈ K, ∃ v ∈ insert y K, u ∣ v + 1) := by
  have htN : t ∈ N := hTriple.symm ▸ by simp
  have hBin (ht : t ∣ p + 1 ∨ t ∣ r + 1) :
      ∃ C K : Finset ℕ, Disjoint C K ∧ C ∪ K = N ∧ C.card ≤ 2 ∧ K.card ≤ 2 ∧
        (∀ r ∈ C, ∃ u ∈ insert p C, r ∣ u + 1) ∧
        (∀ r ∈ K, ∃ u ∈ insert y K, r ∣ u + 1) := by
    refine ⟨{r,t}, {s}, ?_, ?_, (Finset.card_pair hrt).le, by simp, ?_, ?_⟩
    · simpa only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
        not_or] using And.intro hrs.symm hst
    · ext a
      rw [Finset.mem_union, hTriple]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨p, Finset.mem_insert_self _ _, hrDvd⟩
      · rcases ht with ht | ht
        · exact ⟨p, Finset.mem_insert_self _ _, ht⟩
        · exact ⟨r, by simp, ht⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact ⟨y, Finset.mem_insert_self _ _, hsDvd⟩
  have hEleven (ht : t ∣ y + 1 ∨ t ∣ s + 1) :
      ∃ C K : Finset ℕ, Disjoint C K ∧ C ∪ K = N ∧ C.card ≤ 2 ∧ K.card ≤ 2 ∧
        (∀ r ∈ C, ∃ u ∈ insert p C, r ∣ u + 1) ∧
        (∀ r ∈ K, ∃ u ∈ insert y K, r ∣ u + 1) := by
    refine ⟨{r}, {s,t}, by simp [hrs, hrt], ?_,
      by simp, (Finset.card_pair hst).le, ?_, ?_⟩
    · ext a
      rw [Finset.mem_union, hTriple]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact ⟨p, Finset.mem_insert_self _ _, hrDvd⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨y, Finset.mem_insert_self _ _, hsDvd⟩
      · rcases ht with ht | ht
        · exact ⟨y, Finset.mem_insert_self _ _, ht⟩
        · exact ⟨s, by simp, ht⟩
  have hClusters : ∃ C K : Finset ℕ, Disjoint C K ∧ C ∪ K = N ∧ C.card ≤ 2 ∧ K.card ≤ 2 ∧
        (∀ r ∈ C, ∃ u ∈ insert p C, r ∣ u + 1) ∧
        (∀ r ∈ K, ∃ u ∈ insert y K, r ∣ u + 1) := by
    rcases htDvd with ⟨u, huB, _, huDvd⟩ | ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨_, ht⟩
    · change u ∈ B at huB
      rw [hPair] at huB
      rcases Finset.mem_insert.mp huB with rfl | hu
      · exact hBin (Or.inl huDvd)
      · exact (hFree t htN (Finset.mem_singleton.mp hu ▸ huDvd)).elim
    · exact hBin (Or.inr ht)
    · exact hEleven (Or.inl ht)
    · exact hEleven (Or.inr ht)
  exact hClusters

/-- If one of the two large binary factors has no large nonseed recipient,
the three nonseeds split into two successor clusters, each of size at most two. -/
theorem core45_single_binary_supplier_clusters_at_twenty {n b q : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 3 → q ∈ B → (∀ r ∈ N, ¬ r ∣ q + 1) →
      ∃ (p y : ℕ) (C K : Finset ℕ), p ≠ q ∧ B = {p, q} ∧ E = {y} ∧
        Disjoint C K ∧ C ∪ K = N ∧ C.card ≤ 2 ∧ K.card ≤ 2 ∧
        (∀ r ∈ C, ∃ u ∈ insert p C, r ∣ u + 1) ∧
        (∀ r ∈ K, ∃ u ∈ insert y K, r ∣ u + 1) := by
  intro P T G m e B E N hCount hG hN hqB hFree
  obtain ⟨r, s, t, p, y, hrs, hrt, hst, hTriple, hSingle, hpB, _, _, _, hrDvd, hsDvd, htDvd⟩ :=
    core45_three_nonseed_supplier_cases_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  change p ∈ B at hpB
  change N = {r, s, t} at hTriple
  change E = {y} at hSingle
  have hrN : r ∈ N := hTriple.symm ▸ Finset.mem_insert_self _ _
  have hpq : p ≠ q := fun eq => hFree r hrN (eq ▸ hrDvd)
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCard : B.card = 2 := by omega
  have hPair : B = {p, q} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hpB (Finset.singleton_subset_iff.mpr hqB))
    rw [Finset.card_pair hpq, hBCard]
  have hClusters := clusters_of_three hrs hrt hst hTriple hPair hFree hrDvd hsDvd htDvd
  obtain ⟨C, K, hDis, hUnion, hC, hK, hCS, hKS⟩ := hClusters
  exact ⟨p, y, C, K, hpq, hPair, hSingle, hDis, hUnion, hC, hK, hCS, hKS⟩

#print axioms core45_single_binary_supplier_clusters_at_twenty

end OMA.Erdos1052Z11SingleBinarySupplierClustersAtTwenty
