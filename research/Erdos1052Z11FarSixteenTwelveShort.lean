import Erdos1052Z11FarSixteenElevenShort
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11FarPrefixSeedExclusions

namespace OMA.Erdos1052Z11FarSixteenTwelveShort

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11FarSixteenElevenShort (core45_far_eleven_prefix_at_sixteen)
open OMA.Erdos1052Z11FarPrefixSeedExclusions (far_three_prefix_seed_sources)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (eleven_prefix_weight_le_295)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option exponentiation.threshold 6000

/-- The reduced denominator bounds a twelfth exterior prime. Including the first
three exterior primes sharpens the product bound for binary seed divisors. -/
theorem core45_far_twelve_short_with_binary_product_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 12 ∧ (∀ p ∈ U, p < 10 ^ 502) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2672 ∧
      (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 777 ∧ (∏ p ∈ U, p) ≤ 10 ^ 806 ∧
      (∏ p ∈ U.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5), p) ≤ 10 ^ 749 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 502
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight2, hUProd, H, hH, hHCard, hHBig⟩ :=
    core45_far_eleven_prefix_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  change U ⊆ T at hU
  change H ⊆ T \ U at hH
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTail : (P \ D).card ≤ 5 := by
    rw [hAfter, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hPos (p : ℕ) (hp : p ∈ P) : 0 < p := (hP p hp).1.pos
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p :=
    hPos p (Finset.mem_sdiff.mp (hU hp)).1
  have hDen := core45_prefix_reduced_den_le hb hDisjoint hUPos hUProd
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hmPow : L ≤ 2 ^ m :=
    (by decide +kernel : L ≤ 2 ^ 5006).trans (Nat.pow_le_pow_right Nat.zero_lt_two hmLo)
  have hePow : L ≤ 11 ^ e :=
    (by decide +kernel : L ≤ 11 ^ 838).trans (Nat.pow_le_pow_right (by decide) heLo)
  have hSmall : ∃ p ∈ P \ D, p < L := by
    by_contra! hFloor
    exact no_abundance_balance_of_large_tail_at_seven_reduced hPos hDP hDen
      (hTail.trans (by decide)) hFloor hmPow hePow (by decide +kernel) (abundance_eq_of_balance hP E)
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, _, _, hThird, hSeed⟩ :=
    far_three_prefix_seed_sources h hS hm4 he4 hb hCore hAbsent
  let F : Finset ℕ := {x, y, z}
  have hFT : F ⊆ T :=
    Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
  have hFCard : F.card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hxy.ne, (hxy.trans hyz).ne, hyz.ne⟩
  obtain ⟨v, hv⟩ := Finset.sdiff_nonempty_of_card_lt_card
    (show ({x, y} : Finset ℕ).card < U.card by rw [Finset.card_pair hxy.ne, hUCard]; decide)
  obtain ⟨hvU, hvPair⟩ := Finset.mem_sdiff.mp hv
  have hvNe : v ≠ x ∧ v ≠ y := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hvPair
  have hvThird : v ∈ (T.erase x).erase y :=
    Finset.mem_erase.mpr ⟨hvNe.2, Finset.mem_erase.mpr ⟨hvNe.1, hU hvU⟩⟩
  have hzSmall := (hThird v hvThird).trans_lt (hUSmall v hvU)
  have hFSmall (v : ℕ) (hvF : v ∈ F) : v < 5 * 10 ^ 59 := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvF
    rcases hvF with rfl | rfl | rfl
    · exact (hxy.trans hyz).trans hzSmall
    · exact hyz.trans hzSmall
    · exact hzSmall
  have hUFDisjoint : Disjoint (U ∪ F) H := Finset.disjoint_left.mpr fun v hvUF hvH => by
    rcases Finset.mem_union.mp hvUF with hvU | hvF
    · exact (Finset.mem_sdiff.mp (hH hvH)).2 hvU
    · exact (hFSmall v hvF).not_ge
        ((by decide : 5 * 10 ^ 59 ≤ (10 : ℕ) ^ 122).trans (hHBig v hvH))
  have hUFCard : (U ∪ F).card + H.card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hUFDisjoint]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hU hFT)
      (hH.trans Finset.sdiff_subset))
  have hMissingSum : (F \ U).card + U.card = (U ∪ F).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  have hMissingCard : (F \ U).card ≤ 1 := by omega
  have hSmallWithFirst : ∃ p ∈ P \ D, p < L ∧ F ⊆ insert p U := by
    by_cases hIn : F ⊆ U
    · obtain ⟨p, hp, hpSmall⟩ := hSmall
      exact ⟨p, hp, hpSmall, hIn.trans (Finset.subset_insert p U)⟩
    · obtain ⟨p, hp⟩ := Finset.sdiff_nonempty.mpr hIn
      obtain ⟨hpF, hpU⟩ := Finset.mem_sdiff.mp hp
      have hpTU : p ∈ T \ U := Finset.mem_sdiff.mpr ⟨hFT hpF, hpU⟩
      have hDiff : F \ U = {p} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hp)
        simpa only [Finset.card_singleton] using hMissingCard
      refine ⟨p, hAfter.symm ▸ hpTU, (hFSmall p hpF).trans_le (by decide +kernel), ?_⟩
      intro q hqF
      by_cases hqU : q ∈ U
      · exact Finset.mem_insert_of_mem hqU
      · have hqDiff : q ∈ F \ U := Finset.mem_sdiff.mpr ⟨hqF, hqU⟩
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hDiff ▸ hqDiff)))
  obtain ⟨p, hpD, hpSmall, hFIn⟩ := hSmallWithFirst
  obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp (hAfter ▸ hpD)
  have hpWeight2 : padicValNat 2 (p + 1) ≤ 1668 :=
    binary_weight_le_of_bound hpSmall (by decide +kernel)
  have hpWeight11 : padicValNat 11 (p + 1) ≤ 482 := by
    by_contra! hHi
    have hDvd : (11 : ℕ) ^ 483 ∣ p + 1 :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero p)).mpr hHi
    exact (by decide +kernel : L < (11 : ℕ) ^ 483).not_ge
      ((Nat.le_of_dvd (Nat.succ_pos p) hDvd).trans (Nat.succ_le_of_lt hpSmall))
  have hUWeight11 := eleven_prefix_weight_le_295 hUCard hUPos hUProd
  let V := insert p U
  have hV : V ⊆ T := Finset.insert_subset hpT hU
  have hVProd : (∏ q ∈ V, q) ≤ 10 ^ 806 := by
    dsimp only [V]
    rw [Finset.prod_insert hpU]
    calc
      _ ≤ L * 10 ^ 304 := Nat.mul_le_mul hpSmall.le hUProd
      _ = 10 ^ 806 := by dsimp only [L]; rw [← pow_add]
  have hFProd : (10 : ℕ) ^ 57 ≤ ∏ q ∈ F, q := calc
    _ = ∏ _q ∈ F, (10 : ℕ) ^ 19 := by rw [Finset.prod_const, hFCard, ← pow_mul]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => by
      obtain ⟨hqP, hqC⟩ := Finset.mem_sdiff.mp (hFT hq)
      exact (by decide : (10 : ℕ) ^ 19 ≤ 25364273089539473407).trans
        ((floor_and_cases_of_balance hP E hm4 he4 hb hCP q hqP hqC).1)
  let X := (2 ^ m + 1) / 5
  let B := V.filter (fun q => q ∣ X)
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hBF : Disjoint B F := Finset.disjoint_left.mpr fun q hqB hqF =>
    (hSeed q hqF).1 ((Finset.mem_filter.mp hqB).2.trans hXDiv)
  have hBFProd : (∏ q ∈ B, q) * (∏ q ∈ F, q) ≤ 10 ^ 806 := by
    rw [← Finset.prod_union hBF]
    have hBFV : B ∪ F ⊆ V := Finset.union_subset (Finset.filter_subset _ _) hFIn
    exact (Finset.prod_le_prod_of_subset_of_one_le hBFV (fun _ _ => Nat.zero_le _)
      (fun q hq _ => hPos q (Finset.mem_sdiff.mp (hV hq)).1)).trans hVProd
  have hBProd : (∏ q ∈ B, q) ≤ 10 ^ 749 := by
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < (10 : ℕ) ^ 57)
    calc
      (10 : ℕ) ^ 57 * (∏ q ∈ B, q) ≤ (∏ q ∈ F, q) * (∏ q ∈ B, q) :=
        Nat.mul_le_mul_right _ hFProd
      _ = (∏ q ∈ B, q) * (∏ q ∈ F, q) := mul_comm _ _
      _ ≤ 10 ^ 806 := hBFProd
      _ = 10 ^ 57 * 10 ^ 749 := by rw [← pow_add]
  refine ⟨V, hV, ?_, ?_, ?_, ?_, hVProd, hBProd⟩
  · dsimp only [V]
    rw [Finset.card_insert_of_notMem hpU, hUCard]
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpSmall
    · exact (hUSmall q hq).trans_le (by decide +kernel)
  · dsimp only [V]
    rw [Finset.sum_insert hpU]
    omega
  · dsimp only [V]
    rw [Finset.sum_insert hpU]
    omega

/-- The same twelve primes satisfy the original size and valuation bounds. -/
theorem core45_far_twelve_short_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 12 ∧ (∀ p ∈ U, p < 10 ^ 502) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2672 ∧
      (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 777 ∧ (∏ p ∈ U, p) ≤ 10 ^ 806 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨U, hU, hCard, hSmall, hWeight2, hWeight11, hProd, _⟩ :=
    core45_far_twelve_short_with_binary_product_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  exact ⟨U, hU, hCard, hSmall, hWeight2, hWeight11, hProd⟩

#print axioms core45_far_twelve_short_at_sixteen
#print axioms core45_far_twelve_short_with_binary_product_at_sixteen

end OMA.Erdos1052Z11FarSixteenTwelveShort
