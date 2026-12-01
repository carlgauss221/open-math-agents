import Erdos1052Z11FarTwoNonseedPrefixSupplier
import Erdos1052Z11FarThreeBinarySuccessor

namespace OMA.Erdos1052Z11FarTwoNonseedTwoElevenSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTwoNonseedPrefixSupplier (core45_far_two_nonseed_prefix_eleven_supplier)
open OMA.Erdos1052Z11FarThreeBinarySuccessor (core45_far_three_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private core45_sophie_large_blocks from Erdos1052Z11TwoLargeBinarySophieCofactors
open private two_above_floor_of_three_product from Erdos1052Z11FarThreePrefixSupplier

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 14000

/-- The other eleven factor shares the short denominator prefix with the
nonseed supplied by a binary seed factor. -/
theorem core45_far_two_nonseed_two_eleven_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card = 2 → E.card = 2 →
      ∃ r ∈ N, ∃ y ∈ E, ∃ z ∈ E, y ≠ z ∧ E = {y, z} ∧ r + 1 ≤ y ∧ r ∣ y + 1 ∧
        m - 7706 ≤ padicValNat 2 (r + 1) ∧ z < 10 ^ 1928 ∧
        ∃ U ⊆ G, U.card = 3 ∧ (∀ p ∈ U, p < 10 ^ 1928) ∧ (∏ p ∈ U, p) ≤ 10 ^ 3374 ∧
          z ∈ U ∧ ∃ s ∈ N ∩ U, N = {r, s} ∧ r ∉ U ∧ padicValNat 2 (s + 1) ≤ 6404 ∧
            s * z ≤ 10 ^ 3329 ∧ ∃ p ∈ B, s + 1 ≤ p ∧ s ∣ p + 1 := by
  intro P T G m e B E N hCount hm hN hE
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let L := (10 : ℕ) ^ 1928
  let H := (2 : ℕ) ^ (m / 2 + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, hrN, y, hyE, hrBefore, hrDvd, hrWeight,
      U, hUG, hUCard, hUCut, hUProd, s, hsNU, hNPair, hrOut, hsWeight⟩ :=
    core45_far_two_nonseed_prefix_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hN
  change N = {r, s} at hNPair
  change m - 7706 ≤ padicValNat 2 (r + 1) at hrWeight
  obtain ⟨hsN, hsU⟩ := Finset.mem_inter.mp hsNU
  obtain ⟨z, hyz, hESet⟩ : ∃ z, y ≠ z ∧ E = {y, z} := by
    obtain ⟨a, c, hac, hPair⟩ := Finset.card_eq_two.mp hE
    have hyPair : y ∈ ({a, c} : Finset ℕ) := hPair ▸ hyE
    rcases Finset.mem_insert.mp hyPair with hEq | hMem
    · subst a
      exact ⟨c, hac, hPair⟩
    · have hEq := Finset.mem_singleton.mp hMem
      subst c
      exact ⟨a, hac.symm, hPair.trans (Finset.pair_comm _ _)⟩
  have hzE : z ∈ E := hESet ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  obtain ⟨hPrimeG, _, hNotBinary, hBinaryCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 435) h hS hm4 he4 hb hCore
      (by change 12 * (435 + 6) ≤ m; omega)
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hDisj := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition (fun p hp => (hPrimeG p hp).1) hGSize hm4 he4 hDisj
  change G = (B ∪ E) ∪ N at hPart
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBCard : B.card = 3 := by
    have hCounts := congrArg Finset.card hPart
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.card_union_of_disjoint hBE] at hCounts
    omega
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hRawB {p : ℕ} (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd hFive)
  have hBCap (p : ℕ) (hp : p ∈ B) : p ≤ H :=
    hBinaryCap p (Finset.mem_of_mem_filter _ hp) (hRawB hp)
  have hSQK : S ∩ Q ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inl ((Finset.mem_filter.mp hpQ).2.trans
      (Nat.div_dvd_of_dvd hFive))⟩
  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBinarySmall : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 68 := by
    refine (Finset.prod_le_prod_of_subset_of_one_le' hSQK ?_).trans hKProd
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))).pos
  obtain ⟨_, _, _, _, _, _, _, _, _, hFactor⟩ := core45_sophie_large_blocks
    h hS hm4 he4 hb hCore (M := 10 ^ 284) (Nat.pow_le_pow_right (by decide) (by decide))
      (core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount)
  change 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p at hFactor
  have hGap : 5 * 10 ^ 68 * L ^ 2 < (2 : ℕ) ^ (2 * (m / 4)) :=
    (by decide +kernel : 5 * 10 ^ 68 * L ^ 2 < (2 : ℕ) ^ 13264).trans_le
     (Nat.pow_le_pow_right (by decide) (by omega))
  have hBinaryGT : H * L ^ 2 < ∏ p ∈ B, p := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5 * 10 ^ 68)
    calc
      _ = (5 * 10 ^ 68 * L ^ 2) * H := by ac_rfl
      _ < 2 ^ (2 * (m / 4)) * H := Nat.mul_lt_mul_of_pos_right hGap (Nat.pow_pos Nat.zero_lt_two)
      _ = 2 ^ m := by dsimp only [H]; rw [← pow_add, show 2 * (m / 4) + (m / 2 + 1) = m by omega]
      _ < 2 ^ m + 1 := Nat.lt_succ_self _
      _ = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p := hFactor
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hBinarySmall)
  obtain ⟨a, haB, c, hcB, hac, haBig, hcBig⟩ :=
    two_above_floor_of_three_product hBCard hBCap hBinaryGT
  have hrBig : L < r := by
    apply Nat.lt_of_succ_lt_succ
    have hCut : L + 1 < (2 : ℕ) ^ 6405 := by decide +kernel
    exact hCut.trans_le (Nat.le_of_dvd (Nat.succ_pos r)
      ((pow_dvd_pow 2 (show 6405 ≤ padicValNat 2 (r + 1) by omega)).trans pow_padicValNat_dvd))
  have hyBig : L < y := hrBig.trans_le ((Nat.le_succ r).trans hrBefore)
  have haNeR : a ≠ r := fun hEq => Finset.disjoint_left.mp hBN haB (hEq.symm ▸ hrN)
  have hcNeR : c ≠ r := fun hEq => Finset.disjoint_left.mp hBN hcB (hEq.symm ▸ hrN)
  have haNeY : a ≠ y := fun hEq => Finset.disjoint_left.mp hBE haB (hEq.symm ▸ hyE)
  have hcNeY : c ≠ y := fun hEq => Finset.disjoint_left.mp hBE hcB (hEq.symm ▸ hyE)
  have hrNeY : r ≠ y := by omega
  let V : Finset ℕ := {a, c, r, y}
  have hVCard : V.card = 4 := by
    have haOut : a ∉ ({c, r, y} : Finset ℕ) := by simp [hac, haNeR, haNeY]
    have hcOut : c ∉ ({r, y} : Finset ℕ) := by simp [hcNeR, hcNeY]
    dsimp only [V]
    rw [Finset.card_insert_of_notMem haOut, Finset.card_insert_of_notMem hcOut, Finset.card_pair hrNeY]
  have marked {p : ℕ} (hpG : p ∈ G) (hpBig : L < p) : p ∈ G \ U :=
    Finset.mem_sdiff.mpr ⟨hpG, fun hpU => (hUCut p hpU).not_ge hpBig.le⟩
  have hVSub : V ⊆ G \ U := Finset.insert_subset (marked (Finset.mem_of_mem_filter _ haB) haBig)
    (Finset.insert_subset (marked (Finset.mem_of_mem_filter _ hcB) hcBig)
      (Finset.insert_subset (marked (Finset.mem_of_mem_filter _ hrN) hrBig)
        (Finset.singleton_subset_iff.mpr (marked (Finset.mem_of_mem_filter _ hyE) hyBig))))
  have hVExact : G \ U = V :=
    (Finset.eq_of_subset_of_card_le hVSub (by rw [Finset.card_sdiff_of_subset hUG, hGCard, hUCard, hVCard])).symm
  have hzU : z ∈ U := by
    by_contra hzOut
    have hzV : z ∈ V := hVExact ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_filter _ hzE, hzOut⟩
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hzV
    rcases hzV with hz | hz | hz | hz
    · exact Finset.disjoint_left.mp hBE haB (hz ▸ hzE)
    · exact Finset.disjoint_left.mp hBE hcB (hz ▸ hzE)
    · exact Finset.disjoint_left.mp hEN hzE (hz.symm ▸ hrN)
    · exact hyz hz.symm
  have hsz : s ≠ z := fun hEq => Finset.disjoint_left.mp hEN hzE (hEq ▸ hsN)
  have hPair : ({s, z} : Finset ℕ) ⊆ U := Finset.insert_subset hsU (Finset.singleton_subset_iff.mpr hzU)
  have hRest : (U \ {s, z}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hPair, hUCard, Finset.card_pair hsz]
  obtain ⟨x, hRestEq⟩ := Finset.card_eq_one.mp hRest
  have hxU : x ∈ U := (Finset.mem_sdiff.mp (hRestEq ▸ Finset.mem_singleton_self x)).1
  have hxLo : (10 : ℕ) ^ 45 ≤ x := (Finset.mem_filter.mp (hUG hxU)).2.le
  have hSmallProduct : s * z ≤ 10 ^ 3329 := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (10 : ℕ) ^ 45 from Nat.pow_pos (by decide))
    calc
      10 ^ 45 * (s * z) ≤ x * (s * z) := Nat.mul_le_mul_right _ hxLo
      _ = (∏ p ∈ U \ {s, z}, p) * (∏ p ∈ ({s, z} : Finset ℕ), p) := by
        rw [hRestEq, Finset.prod_singleton, Finset.prod_pair hsz]
      _ = ∏ p ∈ U, p := Finset.prod_sdiff hPair
      _ ≤ 10 ^ 3374 := hUProd
      _ = 10 ^ 45 * 10 ^ 3329 := pow_add (10 : ℕ) 45 3329

  obtain ⟨p, hpB, q, hqN, hqDvd⟩ :=
    core45_far_three_large_binary_has_nonseed_successor_divisor h hS hm4 he4 hb hCore hAbsent hCount hm hBCard
  change p ∈ B at hpB
  change q ∈ N at hqN
  have hpG := Finset.mem_of_mem_filter _ hpB
  have hqG := Finset.mem_of_mem_filter _ hqN
  have hqS : q = s := by
    rw [hNPair] at hqN
    exact (Finset.mem_insert.mp hqN).elim
      (fun hEq => False.elim ((hNotBinary r hrN (by omega : m / 3 - 435 ≤ padicValNat 2 (r + 1))
        p hpG (hEq ▸ hqDvd)) (hRawB hpB)))
      Finset.mem_singleton.mp
  obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
  obtain ⟨hqPrime, hqTwo⟩ := hPrimeG q hqG
  have hTwice := two_mul_le hqPrime hqTwo hpPrime hpTwo hqDvd
  have hqLo := hqPrime.two_le
  have hqBefore : q + 1 ≤ p := by omega
  exact ⟨r, hrN, y, hyE, z, hzE, hyz, hESet, hrBefore, hrDvd, hrWeight, hUCut z hzU,
    U, hUG, hUCard, hUCut, hUProd, hzU, s, hsNU, hNPair, hrOut, hsWeight, hSmallProduct,
    p, hpB, hqS ▸ hqBefore, hqS ▸ hqDvd⟩

#print axioms core45_far_two_nonseed_two_eleven_supplier

end OMA.Erdos1052Z11FarTwoNonseedTwoElevenSupplier
