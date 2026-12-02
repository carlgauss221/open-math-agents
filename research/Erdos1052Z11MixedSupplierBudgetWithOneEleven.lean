import Erdos1052Z11DirectPairSeedBudget
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11SmallSuccessorProductAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedSupplierBudgetWithOneEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11DirectPairSeedBudget (two_direct_successors_binary_power_le)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks
  (core45_six_large_two_nonseed_links_of_binary_support)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11SmallSuccessorProductAtTwenty (core45_small_joint_weight_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- The sole large eleven factor supplies the other nonseed. Cancel their
successor valuations using the exact eleven seed, retaining the binary
suppliers and the nonseed supplied by a binary factor. -/
theorem core45_mixed_supplier_budget_with_one_eleven_at_twenty {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let v (x : ℕ) := padicValNat 11 (x + 1)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 2 →
      p ∈ B → q ∈ N → q ∣ p + 1 →
      (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) *
        (11 ^ 80 * (2 ^ padicValNat 2 (q + 1) * 11 ^ (v q + ∑ x ∈ B, v x))) := by
  intro P T G m e B E N v hCount hG hE hN hpB hqN hqDvd
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun x => x ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let J := S.filter (fun x => x ∣ Y)
  let s := ∏ x ∈ J, x
  let w (x : ℕ) := padicValNat 2 (x + 1)
  let W := ∑ x ∈ S, w x
  let V := ∑ x ∈ S, v x
  let Vb := ∑ x ∈ B, v x
  let budget := 80 + V + Vb + v q
  obtain ⟨r, hrN, y, hyE, hqr, hNSet, _, _, _, _, hrDvd, _, _, _⟩ :=
    core45_six_large_two_nonseed_links_of_binary_support h hS hm4 he4 hb hCore
      hCount hG hN hpB hqN hqDvd
  change N = {q, r} at hNSet
  change y ∈ E at hyE
  have hESet : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyE)
      (by rw [hE, Finset.card_singleton])).symm
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (x : ℕ) (hx : x ∈ T) : x.Prime := (hP x (Finset.mem_sdiff.mp hx).1).1
  have hPrimeG (x : ℕ) (hx : x ∈ G) : x.Prime := hPrimeT x (Finset.mem_filter.mp hx).1
  have hBig (x : ℕ) (hx : x ∈ G) : 122 < x :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hx).2
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hrPrime := hPrimeG r hrG
  have hyPrime := hPrimeG y (Finset.mem_of_mem_filter _ hyE)
  have hr11 : Nat.Coprime 11 r := (Nat.coprime_primes (by decide) hrPrime).mpr (by
    have hrLarge := hBig r hrG
    omega)
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ x ∈ T, x at hXY
  change Nat.Coprime X Y at hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint B E at hBE
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hxS hxG =>
    (Finset.mem_filter.mp hxG).2.not_ge (Finset.mem_filter.mp hxS).2
  have hST : S ∪ G = T := by
    ext x
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hJE : Disjoint J E := hSG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hYProduct := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hXY)
  rw [← hST, Finset.filter_union] at hYProduct
  change (∏ x ∈ J ∪ E, x) = Y at hYProduct
  rw [Finset.prod_union hJE, hESet, Finset.prod_singleton] at hYProduct
  change s * y = Y at hYProduct
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * (y * 1 * s) = 1 + 11 ^ e := by
    rw [Nat.mul_one, Nat.mul_comm y s, hYProduct]
    exact Nat.mul_div_cancel' h122
  have hs : 0 < s := Finset.prod_pos fun x hx =>
    (hPrimeT x (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hx))).pos
  have hCoreV : (∑ x ∈ C, v x) ≤ 80 := core45_eleven_successor_weight_le hb
  have hTotal : e = (∑ x ∈ T, v x) + ∑ x ∈ C, v x :=
    (core45_eleven_weight_eq hP hBalance hm4 he4).trans (Finset.sum_sdiff hCoreP).symm
  rw [← hST, Finset.sum_union hSG, hPartition, Finset.sum_union hBEN, Finset.sum_union hBE,
    hESet, Finset.sum_singleton, hNSet, Finset.sum_pair hqr] at hTotal
  change e = V + (Vb + v y + (v q + v r)) + ∑ x ∈ C, v x at hTotal
  have hBudget : e ≤ budget + (v r + 0 + v y + 0) := by dsimp only [budget]; omega
  have hrPower : (2 : ℕ) ^ w r * 11 ^ v r ∣ r + 1 :=
    ((by decide : Nat.Coprime 2 11).pow (w r) (v r)).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd pow_padicValNat_dvd
  have hyPower : (11 : ℕ) ^ v y * r ∣ y + 1 :=
    (hr11.pow_left _).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hrDvd
  have hPower : (2 : ℕ) ^ w r ≤ 11 ^ budget := by
    have hBound := two_direct_successors_binary_power_le
      (r₂ := 1) (w₂ := 0) (v₂ := 0) (z := 1) (c := r) (d := 1) (b := 0)
      hrPrime.pos (by decide) hyPrime.pos (by decide) hs hrPower (by decide)
      (by rfl) hyPower (by decide) hSeed hBudget
    simpa only [Nat.add_zero] using hBound
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ x ∈ N, w x) + 379 at hM
  rw [hG, hN, hNSet, Finset.sum_pair hqr] at hM
  have hmEq : m - 383 = W + (w q + w r) := by omega
  have hUpper : (2 : ℕ) ^ W * 11 ^ V ≤ 2 ^ 14 * 10 ^ 503 :=
    core45_small_joint_weight_at_twenty h hS hm4 he4 hb hCore hCount hG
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

#print axioms core45_mixed_supplier_budget_with_one_eleven_at_twenty

end OMA.Erdos1052Z11MixedSupplierBudgetWithOneEleven
