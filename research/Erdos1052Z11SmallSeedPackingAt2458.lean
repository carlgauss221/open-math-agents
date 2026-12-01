import Erdos1052Z11SeedFreePrefixesAt2458
import Erdos1052Z11NearSixLargeEarlyBinaryWeight
import Erdos1052Z11SmallExteriorWeightAtThree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSeedPackingAt2458

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedFreePrefixesAt2458 (core45_seed_free_prefix_at_2458)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

/-- The prefix and the weight-one seed factors leave little room in the
small-exterior weight budget at exponent 2458. -/
theorem core45_small_seed_packing_at_2458 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2458) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let L := S.filter (fun p => p ∣ X)
    let J := S.filter (fun p => p ∣ Y)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W := ∑ p ∈ S, w p
    T.card ≤ 20 → G.card = 6 → (m = 5314 ∨ m = 5318) → 714 ≤ W →
      1 ≤ L.card ∧ K.card ≤ 2 ∧ J.card ≤ 1 ∧ W ≤ 863 ∧
        (735 ≤ W → T.card = 20 ∧ S.card = 14 ∧ L.card = 1 ∧ J = ∅) := by
  intro P T S G m e X Y L J K w W hCount hG hmCases hW
  obtain ⟨U, hUS, hDis, hPrefix⟩ :=
    core45_seed_free_prefix_at_2458 h hS hm4 he4 hb hCore he hCount hG hmCases
  change U ⊆ S at hUS
  change Disjoint U K at hDis
  change (U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 327) ∨
    (U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 457) at hPrefix
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 2458 at he
  have hIdx : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hmCases with hm | hm <;> rw [hm] <;> decide +kernel
  obtain ⟨x, hxS, hxX⟩ :=
    core45_small_binary_seed_prime_of_early_halves h hS hm4 he4 hb hCore hCount hG hIdx
  have hLPos : 1 ≤ L.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxX⟩⟩
  have hSPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 14 := by omega
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
  have hKWeight (p : ℕ) (hp : p ∈ K) : w p = 1 := by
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
  have hKLJ : K = L ∪ J := by
    ext p
    simp only [K, L, J, Finset.mem_filter, Finset.mem_union]
    tauto
  have hLJ : Disjoint L J := Finset.disjoint_left.mpr fun p hpL hpJ => by
    obtain ⟨hpS, hpX⟩ := Finset.mem_filter.mp hpL
    have hpY := (Finset.mem_filter.mp hpJ).2
    have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hpOne := Nat.dvd_gcd hpX hpY
    rw [hCoprime.gcd_eq_one] at hpOne
    exact (hP p (hSP hpS)).1.ne_one (Nat.dvd_one.mp hpOne)
  have hSeedCount : K.card = L.card + J.card := by rw [hKLJ, Finset.card_union_of_disjoint hLJ]
  let R := S \ (U ∪ K)
  let WR := ∑ p ∈ R, w p
  have hUK : U ∪ K ⊆ S := Finset.union_subset hUS hKS
  have hRCount : R.card + (U.card + K.card) = S.card := by
    have hPart : R.card + (U ∪ K).card = S.card := Finset.card_sdiff_add_card_eq_card hUK
    rwa [Finset.card_union_of_disjoint hDis] at hPart
  have hWeightSplit : W = (∑ p ∈ U, w p) + K.card + WR := by
    have hSum : WR + (∑ p ∈ U ∪ K, w p) = W := Finset.sum_sdiff hUK
    rw [Finset.sum_union hDis, hKSum] at hSum
    omega
  have hRSmall (hThree : R.card ≤ 3) :
      WR ≤ 126 * R.card + 27 ∧ (R.card ≤ 2 → WR ≤ 126 * R.card + 23) :=
    core45_small_subset_binary_weight_le_of_card_le_three h hS hm4 he4 hb hCore
      (show R ⊆ S from Finset.sdiff_subset) hThree
  have hRGeneral : WR ≤ 126 * R.card + 28 :=
    core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore (show R ⊆ S from Finset.sdiff_subset)
  have hKBound : K.card ≤ 2 := by
    by_contra! hMany
    rcases hPrefix with ⟨hNine, hUW⟩ | ⟨hTen, hUW⟩
    · have hFew : R.card ≤ 2 := by omega
      have hUpper := (hRSmall (hFew.trans (by decide))).2 hFew
      omega
    · have hFew : R.card ≤ 2 := by omega
      have hUpper := (hRSmall (hFew.trans (by decide))).2 hFew
      omega
  have hWDual (hDual : K.card = 2) : W ≤ 734 := by
    rcases hPrefix with ⟨hNine, hUW⟩ | ⟨hTen, hUW⟩
    · have hUpper := (hRSmall (show R.card ≤ 3 by omega)).1
      omega
    · have hFew : R.card ≤ 2 := by omega
      have hUpper := (hRSmall (hFew.trans (by decide))).2 hFew
      omega
  have hWCap : W ≤ 863 := by
    by_cases hDual : K.card = 2
    · exact (hWDual hDual).trans (by decide)
    have hOne : K.card = 1 := by omega
    rcases hPrefix with ⟨hNine, hUW⟩ | ⟨hTen, hUW⟩
    · omega
    · have hUpper := (hRSmall (show R.card ≤ 3 by omega)).1
      omega
  refine ⟨hLPos, hKBound, by omega, hWCap, ?_⟩
  intro hHigh
  have hKOne : K.card = 1 := by
    by_contra hNotOne
    have hUpper := hWDual (by omega)
    omega
  have hSFull : S.card = 14 := by
    by_contra hShort
    rcases hPrefix with ⟨hNine, hUW⟩ | ⟨hTen, hUW⟩
    · have hUpper := (hRSmall (show R.card ≤ 3 by omega)).1
      omega
    · have hFew : R.card ≤ 2 := by omega
      have hUpper := (hRSmall (hFew.trans (by decide))).2 hFew
      omega
  exact ⟨by omega, hSFull, by omega, Finset.card_eq_zero.mp (by omega)⟩

#print axioms core45_small_seed_packing_at_2458

end OMA.Erdos1052Z11SmallSeedPackingAt2458
