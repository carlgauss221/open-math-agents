import Erdos1052Z11FarLowerBinaryFloor
import Erdos1052Z11FarBinaryOutsidePrefix
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerElevenBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryFloor (core45_far_binary_seeds_gt_successor_floor_of_26530_le)
open OMA.Erdos1052Z11FarBinaryOutsidePrefix (core45_far_binary_successor_divisor_outside_prefix_of_floor)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix mixed_denominator_prefix_den_le
    mixed_denominator_correction_has_small)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 7500

private theorem far_eleven_seed_bounds_of_two_binary {n b : ℕ}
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
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → (10 : ℕ) ^ 1928 < 11 ^ e →
      1 + 11 ^ e ≤ 122 * 10 ^ 3442 ∧
        (E.card ≤ 2 → 1 + 11 ^ e ≤ 122 * 10 ^ 2960) := by
  intro P T G m e B Y E hCount hm hB hePow
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let L := (10 : ℕ) ^ 1928
  have hmPow : L < 2 ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 1928 < 2 ^ 6406).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  change L < (11 : ℕ) ^ e at hePow
  have hFloor := core45_far_binary_seeds_gt_successor_floor_of_26530_le
    h hS hm4 he4 hb hCore hAbsent hCount hm hB
  have hScale : L ≤ 2 * 11 ^ 69 * 10 ^ 3852 :=
    (by decide +kernel : (10 : ℕ) ^ 1928 ≤ 2 * 11 ^ 69 * 10 ^ 3852)
  have hK : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1

  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let Q := ∏ p ∈ C ∪ S, W p
  have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ Q.den ≤ 10 ^ 478 ∧
    Q * (∏ p ∈ D, W p) = 2 at hModel
  obtain ⟨hD, hDPos, hQ, hQDen, hQBalance⟩ := hModel
  obtain ⟨U₂, hU₂D, hU₂Card, hU₂Cut, hU₂Prod⟩ := exists_mixed_denominator_prefix
    (k := 2) hD.le (by omega) hDPos hQ hQDen hQBalance
  change ∀ p ∈ U₂, p < 10 ^ 964 at hU₂Cut
  change (∏ p ∈ U₂, p) ≤ 10 ^ 1446 at hU₂Prod
  let Q' := Q * ∏ p ∈ U₂, W p
  have hQ' : 0 ≤ Q' := mul_nonneg hQ
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
  have hQ'Den : Q'.den ≤ 10 ^ 1924 := calc
    _ ≤ Q.den * (∏ p ∈ U₂, p) :=
      mixed_denominator_prefix_den_le (R := Q) fun p hp => hDPos p (hU₂D hp)
    _ ≤ 10 ^ 478 * 10 ^ 1446 := Nat.mul_le_mul hQDen hU₂Prod
    _ = _ := (pow_add (10 : ℕ) 478 1446).symm
  have hQ'Balance : Q' * ∏ p ∈ D \ U₂, W p = 2 := by
    dsimp only [Q']
    rw [mul_assoc, mul_comm (∏ p ∈ U₂, W p), Finset.prod_sdiff hU₂D]
    exact hQBalance
  have hRemCard : (D \ U₂).card = 7 := by
    rw [Finset.card_sdiff_of_subset hU₂D, hD, hU₂Card]
  obtain ⟨x, hx, hxCut⟩ := mixed_denominator_correction_has_small
    (L := L) (Finset.card_pos.mp (by omega : 0 < (D \ U₂).card))
    (by omega : (D \ U₂).card ≤ 9) (fun p hp => hDPos p (Finset.mem_sdiff.mp hp).1) hQ'
    ((Nat.mul_le_mul_left 1022 hQ'Den).trans_lt
      (by decide +kernel : (1022 : ℕ) * 10 ^ 1924 < 10 ^ 1928)) hQ'Balance
  obtain ⟨hxD, hxNotU₂⟩ := Finset.mem_sdiff.mp hx
  let U := insert x U₂
  have hUD : U ⊆ D := Finset.insert_subset hxD hU₂D
  have hUCard : U.card = 3 := by rw [Finset.card_insert_of_notMem hxNotU₂, hU₂Card]
  have hUCut (p : ℕ) (hp : p ∈ U) : p < L := by
    rcases Finset.mem_insert.mp hp with hEq | hp₂
    · exact hEq.symm ▸ hxCut
    · exact (hU₂Cut p hp₂).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have hUProd : (∏ p ∈ U, p) ≤ 10 ^ 3374 := by
    rw [Finset.prod_insert hxNotU₂]
    exact (Nat.mul_le_mul hxCut.le hU₂Prod).trans_eq (pow_add (10 : ℕ) 1928 1446).symm
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
    · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmPow.le))
    rcases Finset.mem_insert.mp hpD with hpE | hpG
    · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ hePow.le))
    · exact hpG

  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hLargeG (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hLargeG hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint E N at hEN
  rw [Finset.union_assoc] at hPartition
  have hUEN : U ⊆ E ∪ N := by
    intro p hp
    have hpG := hUG hp
    rw [hPartition] at hpG
    exact (Finset.mem_union.mp hpG).resolve_left fun hpB =>
      (hUCut p hp).not_ge (hScale.trans_lt (hFloor p hpB)).le
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hENCard : (E ∪ N).card = 5 := by
    have hDisjoint : Disjoint B (E ∪ N) := Finset.disjoint_union_right.mpr ⟨hBE, hBN⟩
    rw [hPartition, Finset.card_union_of_disjoint hDisjoint, hB] at hGCard
    omega
  obtain ⟨a, a', haa', hBinaryPair⟩ := Finset.card_eq_two.mp hB
  have haB : a ∈ B := hBinaryPair.symm ▸ Finset.mem_insert_self _ _
  have ha'B : a' ∈ B := hBinaryPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hOutside (p : ℕ) (hp : p ∈ B) : ∃ q ∈ N \ U, q ∣ p + 1 :=
    core45_far_binary_successor_divisor_outside_prefix_of_floor
      h hS hm4 he4 hb hCore hAbsent hCount hK hB hp (hFloor p hp) hUG hUProd
  obtain ⟨r, hr, hrDvd⟩ := hOutside a haB
  obtain ⟨s, hs, hsDvd⟩ := hOutside a' ha'B
  have hrs : r ≠ s := by
    intro hrEq
    subst s
    have hrP := hGP (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hr).1)
    exact haa' (hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
      a (hGP (Finset.mem_of_mem_filter _ haB)) a' (hGP (Finset.mem_of_mem_filter _ ha'B))
      hrDvd hsDvd)

  let R : Finset ℕ := {r, s}
  have hRCard : R.card = 2 := Finset.card_pair hrs
  have hROut : R ⊆ N \ U :=
    Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs)
  have hRN : R ⊆ N := hROut.trans Finset.sdiff_subset
  have hUR : Disjoint U R := Finset.disjoint_left.mpr fun _ hpU hpR =>
    (Finset.mem_sdiff.mp (hROut hpR)).2 hpU
  have hCover : U ∪ R = E ∪ N := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset hUEN (fun p hp => Finset.mem_union_right _ (hRN hp))
    · rw [Finset.card_union_of_disjoint hUR, hUCard, hRCard, hENCard]
  have hEU : E ⊆ U := by
    intro p hpE
    have hpEN := Finset.mem_union_left N hpE
    rw [← hCover] at hpEN
    exact (Finset.mem_union.mp hpEN).resolve_right fun hpR =>
      Finset.disjoint_left.mp hEN hpE (hRN hpR)
  have hEProd : (∏ p ∈ E, p) ≤ 10 ^ 3374 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hEU
      (fun p hp _ => (hPrimeG p (hUG hp)).pos)).trans hUProd

  have hEProdTight (hECard : E.card ≤ 2) : (∏ p ∈ E, p) ≤ 10 ^ 2892 := by
    by_cases hxE : x ∈ E
    · have hEraseSub : E.erase x ⊆ U₂ := by
        intro p hp
        obtain ⟨hpNe, hpE⟩ := Finset.mem_erase.mp hp
        exact (Finset.mem_insert.mp (hEU hpE)).resolve_left hpNe
      have hEraseCard : (E.erase x).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hxE]
        omega
      have hEraseProd : (∏ p ∈ E.erase x, p) ≤ 10 ^ 964 := calc
        _ ≤ ∏ _p ∈ E.erase x, (10 : ℕ) ^ 964 :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (hU₂Cut p (hEraseSub hp)).le
        _ = ((10 : ℕ) ^ 964) ^ (E.erase x).card := Finset.prod_const _
        _ ≤ ((10 : ℕ) ^ 964) ^ 1 := Nat.pow_le_pow_right (by decide +kernel) hEraseCard
        _ = _ := pow_one _
      calc
        _ = x * ∏ p ∈ E.erase x, p := (Finset.mul_prod_erase E (fun p => p) hxE).symm
        _ ≤ 10 ^ 1928 * 10 ^ 964 := Nat.mul_le_mul hxCut.le hEraseProd
        _ = _ := (pow_add (10 : ℕ) 1928 964).symm
    · have hEU₂ : E ⊆ U₂ := fun p hp =>
        (Finset.mem_insert.mp (hEU hp)).resolve_left fun hEq => hxE (hEq ▸ hp)
      exact ((Finset.prod_le_prod_of_subset_of_one_le' hEU₂
        (fun p hp _ => hDPos p (hU₂D hp))).trans hU₂Prod).trans
          (Nat.pow_le_pow_right (by decide) (by decide))

  have hSeedDivisor : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  let J := S.filter (fun p => p ∣ Y)
  have hJK : J ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inr (hpY.trans (Nat.div_dvd_of_dvd hSeedDivisor))⟩
  have hJProd : (∏ p ∈ J, p) ≤ 10 ^ 68 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hJK
      (fun p hp _ => (hPrimeT p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).pos)).trans hK
  have hYProd : (∏ p ∈ T.filter (fun p => p ∣ Y), p) = Y :=
    prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left Y X).trans hXY)
  have hSupport : T.filter (fun p => p ∣ Y) = J ∪ E := by
    ext p
    simp only [J, E, S, G, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpT, hpY⟩
      exact (le_or_gt p (10 ^ 45)).elim (fun hpSmall => Or.inl ⟨⟨hpT, hpSmall⟩, hpY⟩)
        (fun hpLarge => Or.inr ⟨⟨hpT, hpLarge⟩, hpY⟩)
    · rintro (⟨⟨hpT, _⟩, hpY⟩ | ⟨⟨hpT, _⟩, hpY⟩) <;> exact ⟨hpT, hpY⟩
  have hJE : Disjoint J E := Finset.disjoint_left.mpr fun _ hpJ hpE =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpJ).1).2
  rw [hSupport, Finset.prod_union hJE] at hYProd
  have hSeedBound {k : ℕ} (hBound : (∏ p ∈ E, p) ≤ 10 ^ k) :
      1 + 11 ^ e ≤ 122 * 10 ^ (68 + k) := calc
    _ = 122 * Y := (Nat.mul_div_cancel' hSeedDivisor).symm
    _ = 122 * ((∏ p ∈ J, p) * ∏ p ∈ E, p) := congrArg (fun a => 122 * a) hYProd.symm
    _ ≤ 122 * (10 ^ 68 * 10 ^ k) := Nat.mul_le_mul_left 122 (Nat.mul_le_mul hJProd hBound)
    _ = _ := by rw [pow_add]
  exact ⟨hSeedBound hEProd, fun hECard => hSeedBound (hEProdTight hECard)⟩

/-- Two large binary seed divisors force the eleven exponent below 3308
throughout the far window starting at 26530. -/
theorem core45_far_e_lt_3308_of_two_binary_at_26530 {n b : ℕ}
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
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → e < 3308 := by
  intro P T G m e B hCount hm hB
  by_contra! he
  have hePower := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  have heFloor := (by decide +kernel : (10 : ℕ) ^ 1928 < 11 ^ 3308).trans_le hePower
  have hSeedBound :=
    (far_eleven_seed_bounds_of_two_binary h hS hm4 he4 hb hCore hAbsent hCount hm hB heFloor).1
  exact (by decide +kernel : (122 : ℕ) * 10 ^ 3442 < 11 ^ 3308).not_ge
    (hePower.trans ((Nat.le_add_left _ 1).trans hSeedBound))

/-- With at most two large eleven seed divisors, at most one can lie beyond
the first two terms of the denominator prefix. -/
theorem core45_far_e_lt_2845_of_two_binary_at_26530 {n b : ℕ}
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
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → E.card ≤ 2 → e < 2845 := by
  intro P T G m e B Y E hCount hm hB hE
  by_contra! he
  have hePower := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  have heFloor := (by decide +kernel : (10 : ℕ) ^ 1928 < 11 ^ 2845).trans_le hePower
  have hSeedBound :=
    (far_eleven_seed_bounds_of_two_binary h hS hm4 he4 hb hCore hAbsent hCount hm hB heFloor).2 hE
  exact (by decide +kernel : (122 : ℕ) * 10 ^ 2960 < 11 ^ 2845).not_ge
    (hePower.trans ((Nat.le_add_left _ 1).trans hSeedBound))

#print axioms core45_far_e_lt_3308_of_two_binary_at_26530
#print axioms core45_far_e_lt_2845_of_two_binary_at_26530

end OMA.Erdos1052Z11FarLowerElevenBound
