import Erdos1052Z11NearSixLargeEarlyBinaryWeight
import Erdos1052Z11SmallExteriorWeightAtThree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedFreePrefixTailAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 2500

/-- The weight budget at exponent 2446 bounds the number of small seed divisors
and the weight of the small exteriors beyond them and the given prefix. -/
theorem core45_seed_free_prefix_2446_tail_bounds {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    let R := S \ (U ∪ K)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card = 20 → G.card = 6 → (m = 5314 ∨ m = 5318) → U ⊆ S → Disjoint U K →
      ((U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 361) ∨
        (U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 488)) →
      m + 735 ≤ (∑ p ∈ S, w p) + 5314 →
      1 ≤ K.card ∧ K.card ≤ 2 ∧ (∀ p ∈ K, w p = 1) ∧
      R.card = 14 - U.card - K.card ∧
      (∑ p ∈ S, w p) = (∑ p ∈ U, w p) + K.card + ∑ p ∈ R, w p ∧
      (U.card = 9 → m + 374 ≤ (∑ p ∈ R, w p) + K.card + 5314) ∧
      (U.card = 10 → m + 247 ≤ (∑ p ∈ R, w p) + K.card + 5314) ∧
      (R.card = 4 → (∑ p ∈ R, w p) ≤ 532) ∧
      (R.card = 3 → (∑ p ∈ R, w p) ≤ 405) ∧
      (R.card = 2 → (∑ p ∈ R, w p) ≤ 275) := by
  intro P T S G m e K R w hT hG hm hUS hDis hPrefix hW
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 2446 at he
  have hmLo : 5314 ≤ m := by omega
  have hIndex : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hm with hm | hm <;> rw [hm] <;> decide +kernel
  obtain ⟨x, hxS, hxSeed⟩ := core45_small_binary_seed_prime_of_early_halves
    h hS hm4 he4 hb hCore (show T.card ≤ 20 by omega) hG hIndex
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxS, Or.inl hxSeed⟩
  have hKLo : 1 ≤ K.card := Finset.card_pos.mpr ⟨x, hxK⟩
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
  have hKWeight : ∀ p ∈ K, w p = 1 := by
    intro p hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hp))
    rcases (Finset.mem_filter.mp hp).2 with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd h5))
    · have hRaw := hpY.trans (Nat.div_dvd_of_dvd h122)
      rw [Nat.add_comm 1] at hRaw
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hRaw
  have hKSum : (∑ p ∈ K, w p) = K.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) hKWeight]
    simp
  have hSCard : S.card = 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hUK : U ∪ K ⊆ S := Finset.union_subset hUS hKS
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hCardSplit : R.card + (U.card + K.card) = 14 := by
    have hCard : R.card + (U ∪ K).card = S.card := Finset.card_sdiff_add_card_eq_card hUK
    rwa [Finset.card_union_of_disjoint hDis, hSCard] at hCard
  have hWeightSplit : (∑ p ∈ S, w p) = (∑ p ∈ U, w p) + K.card + ∑ p ∈ R, w p := by
    have hSum : (∑ p ∈ R, w p) + (∑ p ∈ U ∪ K, w p) = ∑ p ∈ S, w p :=
      Finset.sum_sdiff hUK
    rw [Finset.sum_union hDis, hKSum] at hSum
    omega
  have hTailSmall (hCard : R.card ≤ 3) :
      (∑ p ∈ R, w p) ≤ 126 * R.card + 27 ∧
        (R.card ≤ 2 → (∑ p ∈ R, w p) ≤ 126 * R.card + 23) :=
    core45_small_subset_binary_weight_le_of_card_le_three h hS hm4 he4 hb hCore hRS hCard
  have hKHi : K.card ≤ 2 := by
    by_contra! hMany
    have hFew : R.card ≤ 2 := by
      rcases hPrefix with ⟨hCard, _⟩ | ⟨hCard, _⟩ <;> omega
    have hUpper := (hTailSmall (hFew.trans (by decide))).2 hFew
    rcases hPrefix with ⟨hCard, hUW⟩ | ⟨hCard, hUW⟩ <;> omega
  refine ⟨hKLo, hKHi, hKWeight, by omega, hWeightSplit, ?_, ?_, ?_, ?_, ?_⟩
  · intro hNine
    rcases hPrefix with ⟨_, hUW⟩ | ⟨hTen, _⟩ <;> omega
  · intro hTen
    rcases hPrefix with ⟨hNine, _⟩ | ⟨_, hUW⟩ <;> omega
  · intro hFour
    have hUpper : (∑ p ∈ R, w p) ≤ 126 * R.card + 28 :=
      core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore hRS
    omega
  · intro hThree
    have hUpper := (hTailSmall hThree.le).1
    omega
  · intro hTwo
    have hUpper := (hTailSmall (show R.card ≤ 3 by omega)).2 hTwo.le
    omega

#print axioms core45_seed_free_prefix_2446_tail_bounds

end OMA.Erdos1052Z11SeedFreePrefixTailAt2446
