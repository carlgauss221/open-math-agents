import Erdos1052Z11Core45LowElevenThreeNonseeds

namespace OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_low_eleven_only_one_nonseed_in_cluster)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1500

/-- The two nonseeds outside the eleven cluster either have direct
binary suppliers or form a chain ending at a binary supplier. -/
theorem core45_remaining_nonseed_topology_of_isolated_eleven_link {n b : ℕ}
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
      ∀ y ∈ E, ∀ r ∈ N, (∀ q ∈ N, q ≠ r → ¬ (q ∣ y + 1 ∨ q ∣ r + 1)) →
        (∑ p ∈ N.erase r, padicValNat 2 (p + 1)) ≤ m / 2 + 10 ∧
          ∃ p q : ℕ, p ≠ q ∧ N.erase r = {p, q} ∧
            ((∃ a ∈ B, ∃ b ∈ B, p ∣ a + 1 ∧ q ∣ b + 1) ∨
             (∃ a ∈ B, p ∣ a + 1 ∧ q ∣ p + 1)) := by
  intro P T G m e B E N hE hN y hyE r hrN hOnly
  let C := N.erase r
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5314 ≤ m := by
    have hs := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    change 2657 ≤ m / 2 at hs
    omega
  obtain ⟨hPrime, hNext, _, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPart, _, hBN, _⟩ :=
    large_seed_support_partition (fun p hp => (hPrime p hp).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPart
  have hNSub : N ⊆ G := Finset.filter_subset _ _
  have hCSub : C ⊆ N := Finset.erase_subset _ _
  have hEOne : E = {y} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hE
    rw [hz] at hyE
    rwa [Finset.mem_singleton.mp hyE]
  have hCNext (p : ℕ) (hpC : p ∈ C) :
      ∃ z, (z ∈ B ∨ z ∈ C) ∧ p + 1 ≤ z ∧ p ∣ z + 1 := by
    obtain ⟨hpr, hpN⟩ := Finset.mem_erase.mp hpC
    obtain ⟨z, hzG, hpz, hDvd⟩ := hNext p hpN
    change z ∈ G at hzG
    have hNo := hOnly p hpN hpr
    refine ⟨z, ?_, hpz, hDvd⟩
    rcases Finset.mem_union.mp (hPart ▸ hzG) with hzSeed | hzN
    · rcases Finset.mem_union.mp hzSeed with hzB | hzE
      · exact Or.inl hzB
      · have hzy : z = y := by simpa [hEOne] using hzE
        exact (hNo (Or.inl (hzy ▸ hDvd))).elim
    · refine Or.inr (Finset.mem_erase.mpr ⟨?_, hzN⟩)
      intro hzr
      exact hNo (Or.inr (hzr ▸ hDvd))
  have hCCard : C.card = 2 := by
    rw [Finset.card_erase_of_mem hrN, hN]
  have hBRaw (z : ℕ) (hz : z ∈ B) : z ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hz).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hSingle {p z : ℕ} (hp : p ∈ C) (hz : z ∈ B) (hDvd : p ∣ z + 1) : w p ≤ m / 4 + 5 := by
    by_contra! hHeavy
    change m / 4 + 5 < padicValNat 2 (p + 1) at hHeavy
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
      (hPrime p (hNSub (hCSub hp))).1.pos (hPrime z (Finset.mem_of_mem_filter _ hz)).1
      hDvd (by omega) (hBRaw z hz)
  have hChain {p q z : ℕ} (hPair : C = {p, q}) (hz : z ∈ B)
      (hpz : p ∣ z + 1) (hqp : q ∣ p + 1) : (∑ p ∈ C, w p) ≤ m / 2 + 10 := by
    have hzC : z ∉ C := fun h => Finset.disjoint_left.mp hBN hz (hCSub h)
    have hzHi := hBinCap z (Finset.mem_of_mem_filter _ hz) (hBRaw z hz)
    change z ≤ (2 : ℕ) ^ (m / 2 + 1) at hzHi
    have h2Pos : 0 < (2 : ℕ) ^ (m / 2 + 1) := Nat.pow_pos (by decide)
    have hzP : z + 1 ≤ (2 : ℕ) ^ (m / 2 + 2) := by
      rw [show m / 2 + 2 = (m / 2 + 1) + 1 by omega, pow_succ]
      omega
    have hCluster := successor_cluster_weight_le
      (fun u hu => (hPrime u (hNSub (hCSub hu))).1)
      (fun u hu => (hPrime u (hNSub (hCSub hu))).1.odd_of_ne_two (hPrime u (hNSub (hCSub hu))).2)
      hzC (fun u hu => by
        simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨z, Finset.mem_insert_self _ _, hpz⟩
        · exact ⟨p, Finset.mem_insert_of_mem (hPair.symm ▸ Finset.mem_insert_self _ _), hqp⟩) hzP
    change (∑ p ∈ C, w p) ≤ m / 2 + 2 + C.card at hCluster
    omega
  obtain ⟨a, b', hab, hAB⟩ := Finset.card_eq_two.mp hCCard
  have hOrdered : ∃ p q : ℕ, C = {p, q} ∧ q < p := by
    by_cases h : b' < a
    · exact ⟨a, b', hAB, h⟩
    · exact ⟨b', a, hAB.trans (Finset.pair_comm _ _), by omega⟩
  obtain ⟨p, q, hPair, hOrder⟩ := hOrdered
  have hpq : p ≠ q := (ne_of_lt hOrder).symm
  have hpC : p ∈ C := hPair.symm ▸ Finset.mem_insert_self _ _
  have hqC : q ∈ C := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨u, hu, hpu, hpDvd⟩ := hCNext p hpC
  have huB : u ∈ B := hu.resolve_right fun huC => by
    simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at huC
    omega
  obtain ⟨v, hv, hqv, hqDvd⟩ := hCNext q hqC
  rcases hv with hvB | hvC
  · have hpW := hSingle hpC huB hpDvd
    have hqW := hSingle hqC hvB hqDvd
    have hWeight : (∑ t ∈ C, w t) ≤ m / 2 + 10 := by
      rw [hPair, Finset.sum_pair hpq]
      omega
    exact ⟨hWeight, p, q, hpq, hPair, Or.inl ⟨u, huB, v, hvB, hpDvd, hqDvd⟩⟩
  · have hvEq : v = p := by
      simpa only [hPair, Finset.mem_insert, Finset.mem_singleton, show v ≠ q by omega, or_false] using hvC
    have hqp : q ∣ p + 1 := hvEq ▸ hqDvd
    exact ⟨hChain hPair huB hpDvd hqp, p, q, hpq, hPair, Or.inr ⟨u, huB, hpDvd, hqp⟩⟩

/-- When the other two nonseeds do not link to the eleven factor or to its
nonseed, their combined binary weight is at most m/2+10. -/
theorem core45_remaining_nonseed_weight_of_isolated_eleven_link {n b : ℕ}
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
      ∀ y ∈ E, ∀ r ∈ N, (∀ q ∈ N, q ≠ r → ¬ (q ∣ y + 1 ∨ q ∣ r + 1)) →
        (∑ p ∈ N.erase r, padicValNat 2 (p + 1)) ≤ m / 2 + 10 := by
  intro P T G m e E N hE hN y hyE r hrN hOnly
  exact (core45_remaining_nonseed_topology_of_isolated_eleven_link h hS hm4 he4 hb hCore
    hE hN y hyE r hrN hOnly).1

/-- In the low-exponent linked case, the other two large nonseeds have
binary terminal suppliers. Their combined binary weight is at most m/2+10. -/
theorem core45_low_eleven_remaining_nonseed_weight {n b : ℕ}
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
        (∑ p ∈ N.erase r, padicValNat 2 (p + 1)) ≤ m / 2 + 10 ∧
          padicValNat 2 (r + 1) ≤ (if e ≤ 382 then 1315 else 1329) := by
  intro P T G m e E N hCount hG hE hN he y hyE r hrN hrDvd
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change e % 4 = 2 at he4
  have hrBound : w r ≤ (if e ≤ 382 then 1315 else 1329) := by
    have hPowLo : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hYPos : 0 < Y := Nat.div_pos (by omega) (by decide)
    have hyY : y ≤ Y := Nat.le_of_dvd hYPos (Finset.mem_filter.mp hyE).2
    have hR : r ≤ y + 1 := Nat.le_of_dvd (Nat.succ_pos y) hrDvd
    have hw : (2 : ℕ) ^ w r ≤ Y + 2 := by
      calc
        _ ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd
        _ ≤ _ := by omega
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    split_ifs with he382
    · have hYCap : Y ≤ (1 + (11 : ℕ) ^ 382) / 122 :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he382) _)
      exact (hw.trans (Nat.add_le_add_right hYCap 2)).trans (by decide +kernel)
    · have hYCap : Y ≤ (1 + (11 : ℕ) ^ 386) / 122 :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) _)
      exact (hw.trans (Nat.add_le_add_right hYCap 2)).trans (by decide +kernel)
  have hOnly := core45_low_eleven_only_one_nonseed_in_cluster h hS hm4 he4 hb hCore hCount hG hE hN he
    y hyE r hrN hrDvd
  exact ⟨core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore hE hN
    y hyE r hrN hOnly, hrBound⟩

#print axioms core45_remaining_nonseed_topology_of_isolated_eleven_link
#print axioms core45_remaining_nonseed_weight_of_isolated_eleven_link
#print axioms core45_low_eleven_remaining_nonseed_weight

end OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
