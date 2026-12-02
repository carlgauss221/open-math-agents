import Erdos1052Z11SeedFreePrefixAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11ExteriorBinaryBudget

namespace OMA.Erdos1052Z11SmallElevenAndOtherNonseedWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SeedFreePrefixAtTwenty (core45_seed_free_prefix_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 16500
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 8000

/-- Every small eleven divisor uses a place outside the seed-free prefix
and has binary successor weight one. With the recipient of the binary
link bounded, the other nonseed must carry the remaining binary weight. -/
theorem core45_eleven_small_count_and_other_nonseed_weight_at_twenty {n b q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let J := S.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → q ≠ r → N = {q, r} →
      padicValNat 2 (q + 1) ≤ m / 4 + 5 →
      J.card ≤ 5 ∧ 2450 + 150 * J.card ≤ padicValNat 2 (r + 1) := by
  intro P T S G m e J N hCount hG hqr hNSet hwq
  let w (x : ℕ) := padicValNat 2 (x + 1)
  let W := ∑ x ∈ S, w x
  let K := S.filter (fun x => x ∣ (2 ^ m + 1) / 5 ∨ x ∣ (1 + 11 ^ e) / 122)
  have hSCard : S.card ≤ 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun x => x ≤ (10 : ℕ) ^ 45)
    omega
  have hSmall (x : ℕ) (hx : x ∈ S) : w x ≤ 150 := by
    by_contra! hToo
    have hxCap : x ≤ 10 ^ 45 := (Finset.mem_filter.mp hx).2
    have hDvd : (2 : ℕ) ^ w x ∣ x + 1 := pow_padicValNat_dvd
    have hSize := (Nat.pow_le_pow_right Nat.zero_lt_two (show 151 ≤ w x by omega)).trans
      (Nat.le_of_dvd (Nat.succ_pos x) hDvd)
    exact (by decide +kernel : (10 : ℕ) ^ 45 + 1 < 2 ^ 151).not_ge
      (hSize.trans (Nat.add_le_add_right hxCap 1))
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hOne (x : ℕ) (hx : x ∈ J) : w x = 1 := by
    obtain ⟨hxS, hxY⟩ := Finset.mem_filter.mp hx
    have hxT := (Finset.mem_filter.mp hxS).1
    have hxP := (Finset.mem_sdiff.mp hxT).1
    have hxErase : x ∈ n.primeFactors.erase 2 := Finset.mem_of_mem_filter _ hxP
    obtain ⟨hx2, hxN⟩ := Finset.mem_erase.mp hxErase
    change e % 4 = 2 at he4
    have hxRaw : x ∣ 11 ^ e + 1 := by
      rw [Nat.add_comm]
      exact hxY.trans (Nat.div_dvd_of_dvd h122)
    exact binary_weight_of_even_seed (a := 11) (j := e)
      (Nat.prime_of_mem_primeFactors hxN) hx2 (by omega) hxRaw
  obtain ⟨U, hUS, hUK, hNear, hFar⟩ :=
    core45_seed_free_prefix_at_twenty h hS hm4 he4 hb hCore hCount hG hmCases
  change Disjoint U K at hUK
  have hJS : J ⊆ S := Finset.filter_subset _ _
  have hJK : J ⊆ K := by
    intro x hx
    obtain ⟨hxS, hxY⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, Or.inr hxY⟩
  have hUJ := hUK.mono_right hJK
  have hUJS : U ∪ J ⊆ S := Finset.union_subset hUS hJS
  have hJSum : (∑ x ∈ J, w x) = J.card := calc
    _ = ∑ _x ∈ J, (1 : ℕ) := Finset.sum_congr rfl hOne
    _ = _ := by simp
  have hSum := Finset.sum_sdiff (f := w) hUJS
  rw [Finset.sum_union hUJ, hJSum] at hSum
  change (∑ x ∈ S \ (U ∪ J), w x) + ((∑ x ∈ U, w x) + J.card) = W at hSum
  have hRest : (∑ x ∈ S \ (U ∪ J), w x) ≤ 150 * (S.card - (U.card + J.card)) := calc
    _ ≤ ∑ _x ∈ S \ (U ∪ J), (150 : ℕ) :=
      Finset.sum_le_sum fun x hx => hSmall x (Finset.mem_sdiff.mp hx).1
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hUJS,
        Finset.card_union_of_disjoint hUJ]
      simp [Nat.mul_comm]
  have hCard : U.card + J.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hUJ]
    exact Finset.card_le_card hUJS
  have hJW : J.card ≤ 5 ∧ W + 149 * J.card ≤ 1077 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨hUC, hUW⟩ := hNear hClose
      change (∑ x ∈ U, w x) ≤ 457 at hUW
      omega
    · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hd => hClose ⟨c, hc, hd⟩
      obtain ⟨hUC, hUW⟩ := hFar hAbsent
      change (∑ x ∈ U, w x) ≤ 327 at hUW
      omega
  have hNCard : N.card = 2 := by rw [hNSet, Finset.card_pair hqr]
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ x ∈ N, w x) + 379 at hM
  rw [hG, hNCard, hNSet, Finset.sum_pair hqr] at hM
  change m = W + (6 - 2) + (w q + w r) + 379 at hM
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hmCases
  change w q ≤ m / 4 + 5 at hwq
  refine ⟨hJW.1, ?_⟩
  change 2450 + 150 * J.card ≤ w r
  omega

#print axioms core45_eleven_small_count_and_other_nonseed_weight_at_twenty

end OMA.Erdos1052Z11SmallElevenAndOtherNonseedWeight
