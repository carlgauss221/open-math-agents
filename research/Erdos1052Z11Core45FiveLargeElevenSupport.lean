import Erdos1052Z11Core45FiveLargeNoLargeEleven
import Erdos1052Z11SuccessorClusterWeight
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeElevenSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45FiveLargeNoLargeEleven (core45_five_large_without_large_eleven)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- Choose a supplier for each prime. Separate those whose successive
suppliers reach the first terminal from the remaining primes. -/
private theorem split_successor_clusters {N : Finset ℕ} {u v : ℕ}
    (hu : u ∉ N) (hv : v ∉ N) (huv : u ≠ v)
    (hNext : ∀ p ∈ N, ∃ q, (q = u ∨ q = v ∨ q ∈ N) ∧ p + 1 ≤ q ∧ p ∣ q + 1) :
    ∃ U V : Finset ℕ, N = U ∪ V ∧ Disjoint U V ∧
      (∀ p ∈ U, ∃ q ∈ insert u U, p + 1 ≤ q ∧ p ∣ q + 1) ∧
      (∀ p ∈ V, ∃ q ∈ insert v V, p + 1 ≤ q ∧ p ∣ q + 1) := by
  classical
  let f (p : ℕ) := if hp : p ∈ N then Classical.choose (hNext p hp) else p
  have hf (p : ℕ) (hp : p ∈ N) :
      (f p = u ∨ f p = v ∨ f p ∈ N) ∧ p + 1 ≤ f p ∧ p ∣ f p + 1 := by
    simp only [f, dif_pos hp]
    exact Classical.choose_spec (hNext p hp)
  let run : ℕ → ℕ → ℕ := Nat.rec id (fun _ go p => go (f p))
  let reaches (p : ℕ) := ∃ k : ℕ, run k p = u
  have hStep (k p : ℕ) : run (k + 1) p = run k (f p) := rfl
  have huReach : reaches u := ⟨0, rfl⟩
  have hvRun (k : ℕ) : run k v = v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hStep, show f v = v by simp [f, hv], ih]
  have hvNoReach : ¬ reaches v := by
    rintro ⟨k, hk⟩
    exact huv ((hvRun k).symm.trans hk).symm
  have hReachStep (p : ℕ) (hp : p ∈ N) : reaches p ↔ reaches (f p) := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        change p = u at hk
        exact (hu (hk ▸ hp)).elim
      | succ k => exact ⟨k, (hStep k p).symm.trans hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, (hStep k p).trans hk⟩
  let : DecidablePred reaches := fun p => Classical.propDecidable (reaches p)
  let U := N.filter reaches
  let V := N \ U
  have hSplit : N = U ∪ V := by
    ext p
    simp only [V, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hp
      by_cases hpU : p ∈ U
      · exact Or.inl hpU
      · exact Or.inr ⟨hp, hpU⟩
    · exact fun hp => hp.elim (Finset.mem_of_mem_filter _) And.left
  have hDisjoint : Disjoint U V := Finset.disjoint_left.mpr fun _ hpU hpV =>
    (Finset.mem_sdiff.mp hpV).2 hpU
  refine ⟨U, V, hSplit, hDisjoint, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpN, hpReach⟩ := Finset.mem_filter.mp hp
    have hReach := (hReachStep p hpN).mp hpReach
    obtain ⟨hWhere, hAfter, hDvd⟩ := hf p hpN
    refine ⟨f p, ?_, hAfter, hDvd⟩
    rcases hWhere with hU | hV | hN
    · exact Finset.mem_insert.mpr (Or.inl hU)
    · exact (hvNoReach (hV ▸ hReach)).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hN, hReach⟩)
  · intro p hp
    obtain ⟨hpN, hpOut⟩ := Finset.mem_sdiff.mp hp
    have hNoReach : ¬ reaches (f p) := fun hReach =>
      hpOut (Finset.mem_filter.mpr ⟨hpN, (hReachStep p hpN).mpr hReach⟩)
    obtain ⟨hWhere, hAfter, hDvd⟩ := hf p hpN
    refine ⟨f p, ?_, hAfter, hDvd⟩
    rcases hWhere with hU | hV | hN
    · exact (hNoReach (hU.symm ▸ huReach)).elim
    · exact Finset.mem_insert.mpr (Or.inl hV)
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨hN, fun hU => hNoReach (Finset.mem_filter.mp hU).2⟩)

/-- If exactly five of the at most twenty exterior primes are large, some
large prime divides the normalized eleven seed. -/
theorem core45_five_large_eleven_support {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 5 → 1 ≤ E.card := by
  intro P T G e E hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  by_contra! hNoEleven
  have hE : E.card = 0 := by omega
  obtain ⟨hNCard, hBCard, hSmall⟩ :=
    core45_five_large_without_large_eleven h hS hm4 he4 hb hCore hCount hG hE
  change N.card = 3 at hNCard
  change B.card = 2 at hBCard
  change (∑ p ∈ S, w p) ≤ 909 at hSmall
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmLo : 5314 ≤ m := by omega
  obtain ⟨hPrimeG, hNext, _, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPartition, _, hBN, _⟩ :=
    large_seed_support_partition (fun p hp => (hPrimeG p hp).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPartition
  have hGPart : G = B ∪ N := by
    rw [hPartition, Finset.card_eq_zero.mp hE, Finset.union_empty]
  have hRaw (p : ℕ) (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hBWeight (p : ℕ) (hp : p ∈ B) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p (hBG hp)
    exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) (hRaw p hp)
  have hBSum : (∑ p ∈ B, w p) = 2 := calc
    _ = ∑ _p ∈ B, (1 : ℕ) := Finset.sum_congr rfl hBWeight
    _ = _ := by simp [hBCard]
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hVal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hSumSplit : (∑ p ∈ S, w p) + ∑ p ∈ G, w p = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  rw [← hSumSplit, hGPart, Finset.sum_union hBN, hBSum] at hVal
  change m = (∑ p ∈ S, w p) + (2 + ∑ p ∈ N, w p) + 379 at hVal
  have hBudget : m ≤ 1290 + ∑ p ∈ N, w p := by omega
  obtain ⟨u, v, huv, hBPair⟩ := Finset.card_eq_two.mp hBCard
  have huB : u ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have hvB : v ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huN : u ∉ N := fun hMem => Finset.disjoint_left.mp hBN huB hMem
  have hvN : v ∉ N := fun hMem => Finset.disjoint_left.mp hBN hvB hMem
  have hNextPair (p : ℕ) (hp : p ∈ N) :
      ∃ q, (q = u ∨ q = v ∨ q ∈ N) ∧ p + 1 ≤ q ∧ p ∣ q + 1 := by
    obtain ⟨q, hq, hAfter, hDvd⟩ := hNext p hp
    change q ∈ G at hq
    refine ⟨q, ?_, hAfter, hDvd⟩
    rcases Finset.mem_union.mp (hGPart ▸ hq) with hqB | hqN
    · have hqCase : q = u ∨ q = v := by
        simpa only [hBPair, Finset.mem_insert, Finset.mem_singleton] using hqB
      exact hqCase.elim Or.inl (fun hv => Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr hqN)
  obtain ⟨U, V, hSplit, hDisjoint, hNextU, hNextV⟩ :=
    split_successor_clusters huN hvN huv hNextPair
  have hUN : U ⊆ N := hSplit.symm ▸ Finset.subset_union_left
  have hVN : V ⊆ N := hSplit.symm ▸ Finset.subset_union_right
  have hCards : U.card + V.card = 3 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hSplit, hNCard]
  have hTerminal {z : ℕ} (hz : z ∈ B) : z + 1 ≤ (2 : ℕ) ^ (m / 2 + 2) := by
    have hpHi : z ≤ (2 : ℕ) ^ (m / 2 + 1) := hBinCap z (hBG hz) (hRaw z hz)
    have hOne : 1 ≤ (2 : ℕ) ^ (m / 2 + 1) := Nat.pow_pos Nat.zero_lt_two
    calc
      _ ≤ 2 ^ (m / 2 + 1) + 1 := Nat.add_le_add_right hpHi 1
      _ ≤ 2 ^ (m / 2 + 1) + 2 ^ (m / 2 + 1) := Nat.add_le_add_left hOne _
      _ = (2 : ℕ) ^ (m / 2 + 1) * 2 := (Nat.mul_two _).symm
      _ = _ := by
        rw [show m / 2 + 2 = (m / 2 + 1) + 1 by omega]
        exact (pow_succ (2 : ℕ) (m / 2 + 1)).symm
  have hCluster {C : Finset ℕ} {z : ℕ}
      (hCN : C ⊆ N) (hz : z ∈ B)
      (hNextC : ∀ p ∈ C, ∃ q ∈ insert z C, p + 1 ≤ q ∧ p ∣ q + 1) :
      (∑ p ∈ C, w p) ≤ m / 2 + 2 + C.card := by
    have hPrime (p : ℕ) (hp : p ∈ C) := hPrimeG p (hNG (hCN hp))
    apply successor_cluster_weight_le (fun p hp => (hPrime p hp).1)
      (fun p hp => (hPrime p hp).1.odd_of_ne_two (hPrime p hp).2)
      (fun hMem => Finset.disjoint_left.mp hBN hz (hCN hMem)) ?_ (hTerminal hz)
    intro p hp
    obtain ⟨q, hq, _, hDvd⟩ := hNextC p hp
    exact ⟨q, hq, hDvd⟩
  have hSingletonWeight {C : Finset ℕ} {z : ℕ}
      (hCN : C ⊆ N) (hz : z ∈ B) (hC : C.card ≤ 1)
      (hNextC : ∀ p ∈ C, ∃ q ∈ insert z C, p + 1 ≤ q ∧ p ∣ q + 1) :
      (∑ p ∈ C, w p) ≤ m / 4 + 5 := by
    have hSingleWeight (p : ℕ) (hp : p ∈ C) : w p ≤ m / 4 + 5 := by
      obtain ⟨q, hq, hAfter, hDvd⟩ := hNextC p hp
      have hqEq : q = z := by
        rcases Finset.mem_insert.mp hq with heq | hqC
        · exact heq
        have hCPair : C = {p} := (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hp) (by simpa only [Finset.card_singleton] using hC)).symm
        have heq := Finset.mem_singleton.mp (hCPair ▸ hqC)
        omega
      subst q
      by_contra! hHeavy
      change m / 4 + 5 < padicValNat 2 (p + 1) at hHeavy
      exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
        (hPrimeG p (hNG (hCN hp))).1.pos (hPrimeG z (hBG hz)).1 hDvd (by omega) (hRaw z hz)
    calc
      _ ≤ ∑ _p ∈ C, (m / 4 + 5) := Finset.sum_le_sum hSingleWeight
      _ = C.card * (m / 4 + 5) := by simp
      _ ≤ 1 * (m / 4 + 5) := Nat.mul_le_mul_right _ hC
      _ = _ := one_mul _
  have hTotal : (∑ p ∈ N, w p) ≤ m / 2 + m / 4 + 10 := by
    rw [hSplit, Finset.sum_union hDisjoint]
    by_cases hU : U.card ≤ 1
    · have hFirst := hSingletonWeight hUN huB hU hNextU
      have hSecond := hCluster hVN hvB hNextV
      omega
    · have hFirst := hCluster hUN huB hNextU
      have hSecond := hSingletonWeight hVN hvB (by omega) hNextV
      omega
  omega

#print axioms core45_five_large_eleven_support

end OMA.Erdos1052Z11Core45FiveLargeElevenSupport
