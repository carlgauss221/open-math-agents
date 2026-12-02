import Erdos1052Z11DirectPairSeedBudget
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11SmallSuccessorProductAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoNonseedMixedSupplierBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11DirectPairSeedBudget (two_direct_successors_binary_power_le)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SmallSuccessorProductAtTwenty (core45_small_joint_weight_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- With two large binary factors and two large nonseeds, the eleven supplier
cancels the seed exponent. The remaining factor is the joint contribution of
the two binary factors and the nonseed supplied by one of them. -/
theorem core45_two_nonseed_power_le_of_mixed_suppliers {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let v (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 →
      ∃ p p' q : ℕ, p ≠ p' ∧ B = {p, p'} ∧ 0 < q ∧ Nat.Coprime 11 q ∧ q ∣ p + 1 ∧
        (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) *
          (11 ^ 80 * (2 ^ padicValNat 2 (q + 1) * 11 ^ (v q + ∑ p ∈ B, v p))) := by
  intro P T G m e B N v hCount hG hB hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  let V := ∑ p ∈ S, v p
  let Vb := ∑ p ∈ B, v p
  obtain ⟨p, _, q, hqN, r, hrN, y, hyE, p', _, z, hzE, hpp', hqr, hyz,
    hBSet, hNSet, hESet, hqDvd, _, _, _, _, hrDvd, _⟩ :=
    core45_six_large_two_nonseed_links h hS hm4 he4 hb hCore hCount hG hB hN
  change y ∈ E at hyE
  change z ∈ E at hzE
  change E = {y, z} at hESet
  change N = {q, r} at hNSet
  change B = {p, p'} at hBSet
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  obtain ⟨hzG, hzY⟩ := Finset.mem_filter.mp hzE
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqN
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyPrime := hPrimeG y hyG
  have hzPrime := hPrimeG z hzG
  have hqPrime := hPrimeG q hqG
  have hrPrime := hPrimeG r hrG
  have hr11 : Nat.Coprime 11 r := (Nat.coprime_primes (by decide) hrPrime).mpr (by
    have hBig := hLarge r hrG
    omega)
  have hq11 : Nat.Coprime 11 q := (Nat.coprime_primes (by decide) hqPrime).mpr (by
    have hBig := hLarge q hqG
    omega)
  obtain ⟨d, hd⟩ := ((Nat.coprime_primes hyPrime hzPrime).mpr hyz).mul_dvd_of_dvd_of_dvd hyY hzY
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * (y * z * d) = 1 + 11 ^ e := by
    rw [← hd]
    exact Nat.mul_div_cancel' h122
  have hdPos : 0 < d := by
    by_contra! hZero
    have hBad : 1 + (11 : ℕ) ^ e = 0 := by
      simpa only [show d = 0 by omega, Nat.mul_zero] using hSeed.symm
    exact Nat.succ_ne_zero _ ((Nat.add_comm _ 1).trans hBad)
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hLarge hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hST : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hCoreV : (∑ p ∈ C, v p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hTotal : e = (∑ p ∈ T, v p) + ∑ p ∈ C, v p :=
    (core45_eleven_weight_eq hP hBalance hm4 he4).trans (Finset.sum_sdiff hCP).symm
  rw [← hST, Finset.sum_union hSG, hPartition, Finset.sum_union hBEN, Finset.sum_union hBE,
    hESet, Finset.sum_pair hyz, hNSet, Finset.sum_pair hqr] at hTotal
  change e = V + (Vb + (v y + v z) + (v q + v r)) + ∑ p ∈ C, v p at hTotal
  let budget := 80 + V + Vb + v q
  have hBudget : e ≤ budget + (v r + 0 + v y + v z) := by dsimp only [budget]; omega
  have hrPower : (2 : ℕ) ^ w r * 11 ^ v r ∣ r + 1 :=
    ((by decide : Nat.Coprime 2 11).pow (w r) (v r)).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd pow_padicValNat_dvd
  have hyPower : (11 : ℕ) ^ v y * r ∣ y + 1 :=
    (hr11.pow_left _).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hrDvd
  have hzPower : (11 : ℕ) ^ v z * 1 ∣ z + 1 := by simpa only [Nat.mul_one] using
    (pow_padicValNat_dvd : (11 : ℕ) ^ v z ∣ z + 1)
  have hPower : (2 : ℕ) ^ w r ≤ 11 ^ budget := by
    have hBound := two_direct_successors_binary_power_le
      (r₂ := 1) (w₂ := 0) (v₂ := 0) (c := r) (d := 1)
      hrPrime.pos (by decide) hyPrime.pos hzPrime.pos hdPos hrPower (by decide)
      (by simp) hyPower hzPower hSeed hBudget
    simpa only [Nat.add_zero] using hBound
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hM
  rw [hG, hN, hNSet, Finset.sum_pair hqr] at hM
  have hmEq : m - 383 = W + (w q + w r) := by omega
  have hUpper : (2 : ℕ) ^ W * 11 ^ V ≤ 2 ^ 14 * 10 ^ 503 :=
    core45_small_joint_weight_at_twenty h hS hm4 he4 hb hCore hCount hG
  refine ⟨p, p', q, hpp', hBSet, hqPrime.pos, hq11, hqDvd, ?_⟩
  change (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * (2 ^ w q * 11 ^ (v q + Vb)))
  calc
    _ = (2 ^ W * 2 ^ w r) * 2 ^ w q := by
      rw [hmEq, pow_add (2 : ℕ) W (w q + w r), pow_add (2 : ℕ) (w q) (w r)]
      ac_rfl
    _ ≤ (2 ^ W * 11 ^ budget) * 2 ^ w q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPower)
    _ = (2 ^ W * 11 ^ V) * (11 ^ 80 * (2 ^ w q * 11 ^ (v q + Vb))) := by
      dsimp only [budget]
      simp only [pow_add]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hUpper

#print axioms core45_two_nonseed_power_le_of_mixed_suppliers

end OMA.Erdos1052Z11TwoNonseedMixedSupplierBudget
