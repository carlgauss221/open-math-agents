import Erdos1052Z11SeedFreePrefixesAt3862Window
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11NearSixLargeEarlyBinaryWeight
import Erdos1052Z11SmallExteriorWeightAtThree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSeedPackingAt3862Window

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedFreePrefixesAt3862Window (core45_seed_free_prefix_at_3862_window)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- The short prefixes bound the number and weight of the small seed factors
and the combined product of the small successors at the three supported binary exponents and eleven exponents 3862, 3898, and 3902. -/
private theorem small_seed_packing_of_supported_binary_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 ∈ ([3862, 3898, 3902] : List ℕ))
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W := ∑ p ∈ S, w p
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      16 + J.card ≤ T.card ∧ K.card ≤ 5 ∧ 1 ≤ L.card ∧ J.card + 1 ≤ K.card ∧
      L.card + J.card = K.card ∧ W ≤ 863 ∧
      (∏ p ∈ S, (p + 1)) ≤ (5000001 * 10 ^ 31 + 1) ^ 10 * (10 ^ 45 + 1) ^ 4 ∧
      (2 ≤ K.card → W ≤ 734) ∧ (3 ≤ K.card → W ≤ 609) ∧
      (4 ≤ K.card → W ≤ 480) ∧ (5 ≤ K.card → W ≤ 332) ∧
      ∃ r, N = {r} ∧ m = W + 384 + w r := by
  intro P T S G m e X Y L J K N w W hCount hG hOne
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hmCases
  obtain ⟨r, hrN⟩ := Finset.card_eq_one.mp hOne
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hWeight
  rw [hG, hOne, hrN, Finset.sum_singleton] at hWeight
  change m = W + (6 - 1) + w r + 379 at hWeight
  have hmEq : m = W + 384 + w r := by omega
  clear hWeight
  obtain ⟨U, hUS, hDis, hPrefix⟩ :=
    core45_seed_free_prefix_at_3862_window h hS hm4 he4 hb hCore he hCount hG hmCases
  clear he hOne
  change U ⊆ S at hUS
  change Disjoint U K at hDis
  change (U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 327 ∧ (∀ p ∈ U, p ≤ 18 * 10 ^ 28)) ∨
    (U.card = 10 ∧ (∑ p ∈ U, w p) ≤ 457 ∧ (∀ p ∈ U, p ≤ 5000001 * 10 ^ 31)) at hPrefix
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hIdx : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hmCases with hm | hm | hm <;> rw [hm] <;> decide +kernel
  clear hmCases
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
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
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
  have hKBound : K.card ≤ 5 := by
    rcases hPrefix with ⟨hNine, _, _⟩ | ⟨hTen, _, _⟩ <;> omega
  have hTMin : 16 + J.card ≤ T.card := by
    rcases hPrefix with ⟨hNine, _, _⟩ | ⟨hTen, _, _⟩ <;> omega
  have hWCap : W ≤ 863 := by
    rcases hPrefix with ⟨hNine, hUW, _⟩ | ⟨hTen, hUW, _⟩
    · omega
    · have hUpper := (hRSmall (show R.card ≤ 3 by omega)).1
      omega
  have hWLinear (hTwo : 2 ≤ K.card) : W + 125 * K.card ≤ 984 := by
    rcases hPrefix with ⟨hNine, hUW, _⟩ | ⟨hTen, hUW, _⟩
    · have hUpper := (hRSmall (show R.card ≤ 3 by omega)).1
      omega
    · have hFew : R.card ≤ 2 := by omega
      have hUpper := (hRSmall (hFew.trans (by decide))).2 hFew
      omega
  have hWOfTwo (hTwo : 2 ≤ K.card) : W ≤ 734 := by
    have hUpper := hWLinear hTwo
    omega
  have hWOfThree (hThree : 3 ≤ K.card) : W ≤ 609 := by
    have hUpper := hWLinear (by omega)
    omega
  have hRZero (hZero : R.card = 0) : WR = 0 := by
    simp [WR, Finset.card_eq_zero.mp hZero]
  have hWOfFour (hFour : 4 ≤ K.card) : W ≤ 480 := by
    rcases hPrefix with ⟨hNine, hUW, _⟩ | ⟨hTen, hUW, _⟩
    · have hFew : R.card ≤ 2 := by omega
      have hUpper := (hRSmall (hFew.trans (by decide))).2 hFew
      omega
    · have hZero := hRZero (by omega)
      omega
  have hWOfFive (hFive : 5 ≤ K.card) : W ≤ 332 := by
    rcases hPrefix with ⟨hNine, hUW, _⟩ | ⟨hTen, _, _⟩
    · have hZero := hRZero (by omega)
      omega
    · omega
  have hProdOfCap (cap k : ℕ) (hUCard : U.card = k) (hCap : ∀ p ∈ U, p ≤ cap) :
      (∏ p ∈ S, (p + 1)) ≤ (cap + 1) ^ k * (10 ^ 45 + 1) ^ (14 - k) := by
    let V := S \ U
    have hVCard : V.card ≤ 14 - k := by
      have hSplit : V.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hUS
      omega
    have hUProd : (∏ p ∈ U, (p + 1)) ≤ (cap + 1) ^ k := calc
      _ ≤ ∏ _p ∈ U, (cap + 1) :=
        Finset.prod_le_prod' fun p hp => Nat.succ_le_succ (hCap p hp)
      _ = _ := by rw [Finset.prod_const, hUCard]
    have hVProd : (∏ p ∈ V, (p + 1)) ≤ (10 ^ 45 + 1) ^ (14 - k) := calc
      _ ≤ ∏ _p ∈ V, ((10 : ℕ) ^ 45 + 1) := Finset.prod_le_prod' fun p hp =>
        Nat.succ_le_succ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      _ = (10 ^ 45 + 1) ^ V.card := Finset.prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) hVCard
    calc
      (∏ p ∈ S, (p + 1)) = (∏ p ∈ U, (p + 1)) * (∏ p ∈ V, (p + 1)) := by
        rw [Nat.mul_comm]
        exact (Finset.prod_sdiff (f := fun p => p + 1) hUS).symm
      _ ≤ _ := Nat.mul_le_mul hUProd hVProd
  have hProdCap : (∏ p ∈ S, (p + 1)) ≤ (5000001 * 10 ^ 31 + 1) ^ 10 * (10 ^ 45 + 1) ^ 4 := by
    rcases hPrefix with ⟨hNine, _, hCap⟩ | ⟨hTen, _, hCap⟩
    · exact (hProdOfCap _ 9 hNine hCap).trans (by decide +kernel)
    · exact hProdOfCap _ 10 hTen hCap
  exact ⟨hTMin, hKBound, hLPos, by omega, hSeedCount.symm, hWCap, hProdCap,
    hWOfTwo, hWOfThree, hWOfFour, hWOfFive, r, hrN, hmEq⟩

/-- The short prefixes bound the number and weight of the small seed factors
and the combined product of the small successors at binary exponent 7522 and eleven exponents 3862, 3898, and 3902. -/
theorem core45_small_seed_packing_at_7522_3862_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 ∈ ([3862, 3898, 3902] : List ℕ))
    (hm7522 : padicValNat 2 n = 7522) :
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W := ∑ p ∈ S, w p
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      16 + J.card ≤ T.card ∧ K.card ≤ 5 ∧ 1 ≤ L.card ∧ J.card + 1 ≤ K.card ∧
      L.card + J.card = K.card ∧ W ≤ 863 ∧
      (∏ p ∈ S, (p + 1)) ≤ (5000001 * 10 ^ 31 + 1) ^ 10 * (10 ^ 45 + 1) ^ 4 ∧
      (2 ≤ K.card → W ≤ 734) ∧ (3 ≤ K.card → W ≤ 609) ∧
      (4 ≤ K.card → W ≤ 480) ∧ (5 ≤ K.card → W ≤ 332) ∧
      ∃ r, N = {r} ∧ 6275 ≤ w r ∧ m = W + 384 + w r := by
  intro P T S G m e X Y L J K N w W hCount hG hOne
  obtain ⟨hTMin, hKBound, hLPos, hJBound, hSeedCount, hWCap, hProdCap,
    hWOfTwo, hWOfThree, hWOfFour, hWOfFive, r, hrN, hmEq⟩ :=
    small_seed_packing_of_supported_binary_exponents h hS hm4 he4 hb hCore he
      (Or.inr (Or.inr hm7522)) hCount hG hOne
  change m = 7522 at hm7522
  change W ≤ 863 at hWCap
  change m = W + 384 + w r at hmEq
  exact ⟨hTMin, hKBound, hLPos, hJBound, hSeedCount, hWCap, hProdCap,
    hWOfTwo, hWOfThree, hWOfFour, hWOfFive, r, hrN, by omega, hmEq⟩

/-- The short prefixes bound the number and weight of the small seed factors
and the combined product of the small successors for eleven exponents 3862, 3898, and 3902. -/
theorem core45_small_seed_packing_at_early_binary_3862_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 ∈ ([3862, 3898, 3902] : List ℕ))
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W := ∑ p ∈ S, w p
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      16 + J.card ≤ T.card ∧ K.card ≤ 5 ∧ 1 ≤ L.card ∧ J.card + 1 ≤ K.card ∧
      L.card + J.card = K.card ∧ W ≤ 863 ∧
      (∏ p ∈ S, (p + 1)) ≤ (5000001 * 10 ^ 31 + 1) ^ 10 * (10 ^ 45 + 1) ^ 4 ∧
      (2 ≤ K.card → W ≤ 734) ∧ (3 ≤ K.card → W ≤ 609) ∧
      (4 ≤ K.card → W ≤ 480) ∧ (5 ≤ K.card → W ≤ 332) ∧
      ∃ r, N = {r} ∧ 4067 ≤ w r ∧ w r ≤ 4934 ∧ m = W + 384 + w r ∧
        (m = 5314 ∨ m = 5318) ∧ (1 ≤ J.card → 4196 ≤ w r) ∧ (2 ≤ J.card → 4321 ≤ w r) ∧
        (3 ≤ J.card → 4450 ≤ w r) ∧ (4 ≤ J.card → 4598 ≤ w r) := by
  intro P T S G m e X Y L J K N w W hCount hG hOne
  have hmAll : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522 :=
    hmCases.elim Or.inl (fun hm => Or.inr (Or.inl hm))
  obtain ⟨hTMin, hKBound, hLPos, hJBound, hSeedCount, hWCap, hProdCap,
    hWOfTwo, hWOfThree, hWOfFour, hWOfFive, r, hrN, hmEq⟩ :=
    small_seed_packing_of_supported_binary_exponents h hS hm4 he4 hb hCore he hmAll hCount hG hOne
  change m = 5314 ∨ m = 5318 at hmCases
  change W ≤ 863 at hWCap
  change m = W + 384 + w r at hmEq
  change J.card + 1 ≤ K.card at hJBound
  change 2 ≤ K.card → W ≤ 734 at hWOfTwo
  change 3 ≤ K.card → W ≤ 609 at hWOfThree
  change 4 ≤ K.card → W ≤ 480 at hWOfFour
  change 5 ≤ K.card → W ≤ 332 at hWOfFive
  refine ⟨hTMin, hKBound, hLPos, hJBound, hSeedCount, hWCap, hProdCap,
    hWOfTwo, hWOfThree, hWOfFour, hWOfFive,
    r, hrN, by omega, by omega, hmEq, hmCases, ?_, ?_, ?_, ?_⟩
  · intro hJOne
    have hU := hWOfTwo (by omega)
    omega
  · intro hJTwo
    have hU := hWOfThree (by omega)
    omega
  · intro hJThree
    have hU := hWOfFour (by omega)
    omega
  · intro hJFour
    have hU := hWOfFive (by omega)
    omega

#print axioms core45_small_seed_packing_at_7522_3862_window
#print axioms core45_small_seed_packing_at_early_binary_3862_window

end OMA.Erdos1052Z11SmallSeedPackingAt3862Window
