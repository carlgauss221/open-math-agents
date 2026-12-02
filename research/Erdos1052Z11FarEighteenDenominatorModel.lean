import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEighteenDenominatorModel

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_nine_small_prefix)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_of_seven_large)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11MixedDenominatorGap (mixed_denominator_all_bounded)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 125000

/-- Eleven small exterior primes together have product at most `10^284`. -/
theorem core45_far_eleven_small_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (∏ p ∈ S, p) ≤ 10 ^ 284 := by
  intro P T S hCount
  obtain ⟨_, hGCard, hSCard, hSmall, _⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change S.card = 11 at hSCard
  obtain ⟨U, hUS, hUCard, hUProd⟩ := core45_far_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  obtain ⟨_, V, hVT, hVCard, hVShort, _⟩ :=
    core45_far_ten_small_of_seven_large h hS hm4 he4 hb hCore hAbsent hCount hGCard.ge
  have hNot : ¬ V ⊆ U := by
    intro hVU
    have hCard := Finset.card_le_card hVU
    omega
  obtain ⟨x, hxV, hxU⟩ := Finset.not_subset.mp hNot
  have hxShort : x ≤ 10 ^ 30 := (hVShort x hxV).le.trans (by decide)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hVT hxV, hxShort.trans (by decide)⟩
  have hInsert := Finset.insert_subset hxS hUS
  have hInsertCard : (insert x U).card = 10 := by rw [Finset.card_insert_of_notMem hxU, hUCard]
  have hOne : (S \ insert x U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hInsert, hSCard, hInsertCard]
  have hRem : (∏ p ∈ S \ insert x U, p) ≤ 10 ^ 34 := calc
    _ ≤ ∏ _p ∈ S \ insert x U, (10 : ℕ) ^ 34 :=
      Finset.prod_le_prod' fun p hp => hSmall p (Finset.mem_sdiff.mp hp).1
    _ = 10 ^ 34 := by rw [Finset.prod_const, hOne, pow_one]
  rw [← Finset.prod_sdiff hInsert, Finset.prod_insert hxU]
  calc
    _ ≤ 10 ^ 34 * (10 ^ 30 * 10 ^ 220) := Nat.mul_le_mul hRem (Nat.mul_le_mul hxShort hUProd)
    _ = _ := by rw [← pow_add, ← pow_add]

/-- Any exterior prefix with bounded product gives a mixed denominator model. -/
theorem core45_denominator_model_of_exterior_prefix {n b M : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T \ U
    let m := padicValNat 2 n
    let e := n.factorization 11
    let R := ∏ p ∈ C ∪ U, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    U ⊆ T → (∏ p ∈ U, p) ≤ M → D.card = G.card + 2 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 194 * M ∧ R * (∏ p ∈ D, W p) = 2 := by
  intro P C T G m e R D hUT hUProd
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hUP : U ⊆ P := hUT.trans Finset.sdiff_subset
  have hGP : G ⊆ P := fun p hp => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hNoCore : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hUT hpU)).2 hpC
  have h2G : (2 : ℕ) ^ m ∉ G := by
    intro hp
    have hpPrime := (hP _ (hGP hp)).1
    have hExp := ((Nat.Prime.pow_eq_iff (a := 2) (k := m) hpPrime).mp rfl).2
    omega
  have h11G : (11 : ℕ) ^ e ∉ G := by
    intro hp
    have hpPrime := (hP _ (hGP hp)).1
    have hExp := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) hpPrime).mp rfl).2
    omega
  have hPowers : (2 : ℕ) ^ m ≠ 11 ^ e := by
    intro hEq
    have hBases := (Nat.Prime.pow_inj' (by decide : Nat.Prime 2) (by decide : Nat.Prime 11)
      (by omega) (by omega) hEq).1
    omega
  have h2D : (2 : ℕ) ^ m ∉ insert (11 ^ e) G := by
    rw [Finset.mem_insert]
    exact not_or_intro hPowers h2G
  have hDCard : D.card = G.card + 2 := by
    change (insert (2 ^ m) (insert (11 ^ e) G)).card = G.card + 2
    rw [Finset.card_insert_of_notMem h2D, Finset.card_insert_of_notMem h11G]
  have hPos (p : ℕ) (hp : p ∈ D) : 0 < p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact pow_pos (by decide) _
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact pow_pos (by decide) _
    exact (hP p (hGP hp)).1.pos
  have hSplit : P \ (C ∪ U) = G := by
    ext p
    simp only [G, T, Finset.mem_union, Finset.mem_sdiff, not_or, and_assoc]
  have hSeed : W (2 ^ m) * W (11 ^ e) = seedRatio m e := by
    simp only [W, seedRatio, Nat.cast_pow, Nat.cast_ofNat]
  have hR : 0 ≤ R := Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
  have hDen : R.den ≤ 10 ^ 194 * M :=
    core45_prefix_reduced_den_le_of_product hb hNoCore (fun p hp => (hP p (hUP hp)).1.pos) hUProd
  refine ⟨hDCard, hPos, hR, hDen, ?_⟩
  change R * (∏ p ∈ insert (2 ^ m) (insert (11 ^ e) G), W p) = 2
  rw [Finset.prod_insert h2D, Finset.prod_insert h11G, ← mul_assoc (W (2 ^ m)), hSeed]
  calc
    _ = seedRatio m e * ((∏ p ∈ G, W p) * ∏ p ∈ C ∪ U, W p) := by dsimp only [R]; ring
    _ = 2 := by
      rw [← hSplit, Finset.prod_sdiff (Finset.union_subset hCP hUP)]
      exact abundance_eq_of_balance hP E

/-- The core and small exteriors form a rational prefix. The large exteriors
and both seed powers give distinct denominators. -/
theorem core45_denominator_model_of_small_product {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let R := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    (∏ p ∈ S, p) ≤ M → D.card = G.card + 2 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 194 * M ∧ R * (∏ p ∈ D, W p) = 2 := by
  intro P C T S G m e R D hSProd
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hG : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hpT, hpOut⟩
      exact ⟨hpT, lt_of_not_ge (fun hpSmall => hpOut ⟨hpT, hpSmall⟩)⟩
    · rintro ⟨hpT, hpLarge⟩
      exact ⟨hpT, fun hp => hpLarge.not_ge hp.2⟩
  dsimp only [D]
  rw [← hG]
  exact core45_denominator_model_of_exterior_prefix (U := S) (M := M)
    h hS hm4 he4 hb hCore hST hSProd

/-- The core and small exteriors form a rational prefix. Seven large
exteriors and the two seed powers provide nine distinct denominators. -/
theorem core45_eighteen_denominator_model_of_small_product {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let R := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    G.card = 7 → (∏ p ∈ S, p) ≤ M → D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 194 * M ∧ R * (∏ p ∈ D, W p) = 2 := by
  intro P C T S G m e R D hGCard hSProd
  obtain ⟨hCard, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hCard
  exact ⟨by omega, hPos, hR, hDen, hBalance⟩

/-- The far core and its eleven small exteriors bound the reduced prefix
denominator by `10^478`. -/
theorem core45_far_eighteen_denominator_model {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let R := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    T.card ≤ 18 → D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 478 ∧ R * (∏ p ∈ D, W p) = 2 := by
  intro P C T S G m e R D hCount
  have hG : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hDCard, hDPos, hR, hDen, hBal⟩ :=
    core45_eighteen_denominator_model_of_small_product h hS hm4 he4 hb hCore hG hSProd
  exact ⟨hDCard, hDPos, hR, hDen.trans_eq (pow_add 10 194 284).symm, hBal⟩

/-- A far profile with eighteen exteriors has an effective eleven-exponent bound. -/
theorem core45_far_eighteen_eleven_exponent_lt_118488 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → n.factorization 11 < 118488 := by
  intro P T hCount
  let G := T.filter (fun p => (10 : ℕ) ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  obtain ⟨hCard, hPos, hR, hDen, hBal⟩ :=
    core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  have heD : 11 ^ e ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have heCut := mixed_denominator_all_bounded hCard hPos hR hDen hBal _ heD
  change e < 118488
  by_contra! hBig
  exact heCut.not_ge ((by decide +kernel : (10 : ℕ) ^ 123392 ≤ 11 ^ 118488).trans
    (Nat.pow_le_pow_right (by decide) hBig))

#print axioms core45_far_eleven_small_product
#print axioms core45_denominator_model_of_exterior_prefix
#print axioms core45_denominator_model_of_small_product
#print axioms core45_eighteen_denominator_model_of_small_product
#print axioms core45_far_eighteen_denominator_model
#print axioms core45_far_eighteen_eleven_exponent_lt_118488

end OMA.Erdos1052Z11FarEighteenDenominatorModel
