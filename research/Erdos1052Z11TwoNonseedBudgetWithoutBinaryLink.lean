import Erdos1052Z11DirectPairSeedBudget
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11SmallSuccessorProductAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoNonseedBudgetWithoutBinaryLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11DirectPairSeedBudget
  (two_direct_successors_binary_power_le two_successors_in_chain_binary_power_le)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11SmallSuccessorProductAtTwenty (core45_small_joint_weight_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- With one large eleven factor and two large nonseeds, absence of a
binary supplier lets their successor powers cancel the eleven exponent. -/
theorem core45_two_nonseed_power_le_without_binary_link {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 2 →
      (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
      2 ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + ∑ p ∈ B, padicValNat 11 (p + 1)) := by
  intro P T G m e B E N hCount hG hE hN hNoBinary
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let J := S.filter (fun p => p ∣ Y)
  let s := ∏ p ∈ J, p
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let v (p : ℕ) := padicValNat 11 (p + 1)
  let W := ∑ p ∈ S, w p
  let V := ∑ p ∈ S, v p
  let Vb := ∑ p ∈ B, v p
  let budget := 80 + Vb + V
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (Finset.mem_filter.mp hp).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change Nat.Coprime X Y at hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hSUnionG : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  obtain ⟨y, hESet⟩ := Finset.card_eq_one.mp hE
  obtain ⟨r, q, hrq, hNSet⟩ := Finset.card_eq_two.mp hN
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hqN : q ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hyG : y ∈ G := (Finset.mem_filter.mp (hESet.symm ▸ Finset.mem_singleton_self y : y ∈ E)).1
  have hSupport : T.filter (fun p => p ∣ Y) = J ∪ E := calc
    _ = (S ∪ G).filter (fun p => p ∣ Y) :=
      (congrArg (fun U : Finset ℕ => U.filter (fun p => p ∣ Y)) hSUnionG).symm
    _ = _ := Finset.filter_union _ _ _
  have hJE : Disjoint J E := hSG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hYProduct := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hXY)
  rw [hSupport, Finset.prod_union hJE, hESet, Finset.prod_singleton] at hYProduct
  change s * y = Y at hYProduct
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * (y * s) = 1 + 11 ^ e := by
    rw [Nat.mul_comm y s, hYProduct]
    exact Nat.mul_div_cancel' h122
  have hs : 0 < s := Finset.prod_pos fun p hp =>
    (hPrimeT p (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).pos
  have hy := (hPrimeG y hyG).pos
  have hr := (hPrimeG r (hNG hrN)).pos
  have hq := (hPrimeG q (hNG hqN)).pos
  have hPairOutside : r ∉ ({q} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hrq
  have hCoreV : (∑ p ∈ C, v p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hTotal : e = (∑ p ∈ T, v p) + ∑ p ∈ C, v p := by
    change C ⊆ P at hCoreP
    exact (core45_eleven_weight_eq hP hBalance hm4 he4).trans (Finset.sum_sdiff hCoreP).symm
  rw [← hSUnionG, Finset.sum_union hSG, hPartition, Finset.sum_union hBEN,
    Finset.sum_union hBE] at hTotal
  change e = V + (Vb + (∑ p ∈ E, v p) + (∑ p ∈ N, v p)) + ∑ p ∈ C, v p at hTotal
  rw [hESet, Finset.sum_singleton, hNSet, Finset.sum_insert hPairOutside, Finset.sum_singleton] at hTotal
  change e = V + (Vb + v y + (v r + v q)) + ∑ p ∈ C, v p at hTotal
  have hBudget : e ≤ budget + (v r + v q + v y) := by dsimp only [budget]; omega
  have hUpper : 2 ^ W * 11 ^ V ≤ 2 ^ 14 * 10 ^ 503 :=
    core45_small_joint_weight_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hM
  rw [hG, hN, hNSet, Finset.sum_insert hPairOutside, Finset.sum_singleton] at hM
  have hmEq : m - 383 = W + (w r + w q) := by omega
  have hasSupplier (p : ℕ) (hp : p ∈ N) :
      ∃ a : ℕ, (a = y ∨ a = r ∨ a = q) ∧ p + 1 ≤ a ∧ p ∣ a + 1 := by
    obtain ⟨a, ha, hOrder, hLink⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hp
    change a ∈ G at ha
    rw [hPartition] at ha
    refine ⟨a, ?_, hOrder, hLink⟩
    rcases Finset.mem_union.mp ha with hSources | hNonseed
    · rcases Finset.mem_union.mp hSources with hBin | hEleven
      · exact (hNoBinary a hBin p hp hLink).elim
      · exact Or.inl (Finset.mem_singleton.mp (hESet ▸ hEleven))
    · exact Or.inr (by simpa only [hNSet, Finset.mem_insert, Finset.mem_singleton] using hNonseed)
  obtain ⟨ur, hur, hurOrder, hurLink⟩ := hasSupplier r hrN
  obtain ⟨uq, huq, huqOrder, huqLink⟩ := hasSupplier q hqN
  have hLinks :
      (r ∣ y + 1 ∧ q ∣ y + 1) ∨
      (r ∣ q + 1 ∧ q ∣ y + 1) ∨ (q ∣ r + 1 ∧ r ∣ y + 1) := by
    rcases hur with hEq | hEq | hEq
    · subst ur
      rcases huq with hEq | hEq | hEq
      · exact Or.inl ⟨hurLink, hEq ▸ huqLink⟩
      · exact Or.inr (Or.inr ⟨hEq ▸ huqLink, hurLink⟩)
      · omega
    · omega
    · subst ur
      rcases huq with hEq | hEq | hEq
      · exact Or.inr (Or.inl ⟨hurLink, hEq ▸ huqLink⟩)
      · omega
      · omega
  have primeCoprime {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
      Nat.Coprime a b := by
    apply ha.coprime_iff_not_dvd.mpr
    intro hDvd
    rcases (Nat.dvd_prime hb).mp hDvd with hOne | hEq
    · exact ha.ne_one hOne
    · exact hne hEq
  have nonseedPrime (p : ℕ) (hp : p ∈ N) : p.Prime := hPrimeG p (hNG hp)
  have nonseedTwo (p : ℕ) (hp : p ∈ N) : Nat.Coprime 2 p :=
    primeCoprime (by decide) (nonseedPrime p hp) (by
      have hLower := (Finset.mem_filter.mp (hNG hp)).2
      omega)
  have nonseedEleven (p : ℕ) (hp : p ∈ N) : Nat.Coprime 11 p :=
    primeCoprime (by decide) (nonseedPrime p hp) (by
      have hLower := (Finset.mem_filter.mp (hNG hp)).2
      omega)
  have successorDvd (p : ℕ) : 2 ^ w p * 11 ^ v p ∣ p + 1 :=
    (((by decide : Nat.Coprime 2 11).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd pow_padicValNat_dvd
  have chain {a b : ℕ} (ha : a ∈ N) (hb : b ∈ N) (hAB : a ∣ b + 1)
      (hY : b ∣ y + 1) (hBound : e ≤ budget + (v a + v b + v y)) :
      2 ^ (w a + w b) ≤ 11 ^ budget := by
    have hMiddleCoprime : Nat.Coprime (2 ^ w b * 11 ^ v b) a :=
      ((nonseedTwo a ha).pow_left _).mul_left ((nonseedEleven a ha).pow_left _)
    have hMiddle : (2 ^ w b * 11 ^ v b) * a ∣ b + 1 :=
      hMiddleCoprime.mul_dvd_of_dvd_of_dvd (successorDvd b) hAB
    have hTop : 11 ^ v y * b ∣ y + 1 :=
      ((nonseedEleven b hb).pow_left _).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hY
    exact two_successors_in_chain_binary_power_le (nonseedPrime a ha).pos
      (nonseedPrime b hb).pos hy hs (successorDvd a) hMiddle hTop hSeed hBound
  have hPower : 2 ^ (w r + w q) ≤ 11 ^ budget := by
    rcases hLinks with ⟨hrY, hqY⟩ | ⟨hrQ, hqY⟩ | ⟨hqR, hrY⟩
    · have hPairCoprime := primeCoprime (nonseedPrime r hrN) (nonseedPrime q hqN) hrq
      have hDvd : r * q ∣ y + 1 := hPairCoprime.mul_dvd_of_dvd_of_dvd hrY hqY
      have hTopCoprime : Nat.Coprime (11 ^ v y) (r * q) :=
        ((nonseedEleven r hrN).mul_right (nonseedEleven q hqN)).pow_left _
      have hTop : 11 ^ v y * (r * q) ∣ y + 1 :=
        hTopCoprime.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hDvd
      apply two_direct_successors_binary_power_le (z := 1) (c := r * q) (d := 1) (b := 0)
        hr hq hy (by decide) hs (successorDvd r) (successorDvd q) (by simp) hTop (by decide)
      · simpa only [Nat.mul_one] using hSeed
      · simpa only [Nat.add_zero] using hBudget
    · exact chain hrN hqN hrQ hqY hBudget
    · have hBound : e ≤ budget + (v q + v r + v y) := by omega
      simpa only [Nat.add_comm (w q) (w r)] using chain hqN hrN hqR hrY hBound
  change 2 ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + Vb)
  calc
    2 ^ (m - 383) = 2 ^ W * 2 ^ (w r + w q) := by rw [hmEq, pow_add]
    _ ≤ 2 ^ W * 11 ^ budget := Nat.mul_le_mul_left _ hPower
    _ = (2 ^ W * 11 ^ V) * 11 ^ (80 + Vb) := by
      have hSum : budget = V + (80 + Vb) := by dsimp only [budget]; omega
      rw [hSum, pow_add, Nat.mul_assoc]
    _ ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + Vb) := Nat.mul_le_mul_right _ hUpper

#print axioms core45_two_nonseed_power_le_without_binary_link

end OMA.Erdos1052Z11TwoNonseedBudgetWithoutBinaryLink
