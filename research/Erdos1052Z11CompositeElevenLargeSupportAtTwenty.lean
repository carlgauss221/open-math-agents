import Erdos1052Z11CompositeElevenHalfAtTwenty
import Erdos1052Z11CompositeElevenSeedPairsAtTwenty
import Erdos1052Z11EightLargeElevenCapsAtTwenty
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeElevenLargeSupportAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_at_most_nine_large_at_twenty)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenCapsAtTwenty (core45_eight_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenExponentConstants (eightLargeElevenCap)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6500

private theorem seed_at_mono {i j : ℕ} (h : i ≤ j) : seedAt i ≤ seedAt j :=
  Nat.div_le_div_right (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.mul_le_mul_left 2 h)) 1)

private theorem seed_at_lower {i : ℕ} (hi : 191 ≤ i) : (10 : ℕ) ^ 361 < seedAt i :=
  (by decide +kernel : (10 : ℕ) ^ 361 < seedAt 191).trans_le (seed_at_mono hi)

private theorem seed_at_le_pow (i : ℕ) : seedAt i ≤ (11 : ℕ) ^ (2 * i) := by
  unfold seedAt
  apply Nat.div_le_of_le_mul
  have hPos : 0 < (11 : ℕ) ^ (2 * i) := Nat.pow_pos (by decide)
  omega

private theorem seed_pair_index_sum_le {i j : ℕ}
    (hi : 191 ≤ i) (hj : 191 ≤ j) (hProd : i * j ≤ 239549) : i + j ≤ 1445 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hExpand : (191 + a) * (191 + b) + 191 ^ 2 =
      191 * ((191 + a) + (191 + b)) + a * b := by ring
  omega

private theorem seed_power_le_3010 {i : ℕ} (hi : i ≤ 1445) :
    (11 : ℕ) ^ (2 * i) ≤ (10 : ℕ) ^ 3010 :=
  (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.mul_le_mul_left 2 hi)).trans
    (by decide +kernel)

/-- Eight or more large exteriors bound the product of the remaining small ones. -/
theorem core45_small_exterior_product_le_at_twenty_of_eight_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 8 ≤ G.card → (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 361 := by
  intro P T S G hCount hEightLo
  by_cases hEight : G.card = 8
  · obtain ⟨_,_,_,_,_,_,_,_,hNear,_⟩ :=
      core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hEight
    exact hNear
  have hGHi : G.card ≤ 9 := core45_at_most_nine_large_at_twenty h hS hm4 he4 hb hCore hCount
  have hNine : G.card = 9 := by omega
  obtain ⟨_,_,_,hNear,_⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hNear
  rw [hNine] at hNear
  exact hNear.trans (Nat.pow_le_pow_right (by decide) (by decide))

/-- The two short seed blocks have a joint bound from their half-index product. -/
theorem core45_composite_eleven_small_factor_subset_le_3010_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → 8 ≤ G.card → ¬ t.Prime →
      ∃ F ⊆ E, F.card = (if t ∈ squareHalfIndices then 1 else 2) ∧
        (∏ p ∈ F, p) ≤ (10 : ℕ) ^ 3010 := by
  intro P T G t Y E hCount hEightLo hComp
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let e := n.factorization 11
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have heDouble : 2 * t = e := by dsimp only [t, e]; omega
  obtain ⟨i,j,hiOdd,hjOdd,hiLo,hjLo,_,_,hPair,hCoprime,hSquare⟩ :=
    composite_eleven_seed_pair_of_mem ht
  have hIndexSum : i + j ≤ 1445 :=
    seed_pair_index_sum_le hiLo hjLo (hPair ▸ (composite_eleven_half_indices_at_twenty_range t ht).2)
  have hiDvd : i ∣ t := ⟨j,hPair⟩
  have hjDvd : j ∣ t := ⟨i,hPair.trans (Nat.mul_comm i j)⟩
  have hSmallProd : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 361 :=
    core45_small_exterior_product_le_at_twenty_of_eight_large h hS hm4 he4 hb hCore hCount hEightLo
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have block_dvd {k : ℕ} (hkOdd : Odd k) (hkDvd : k ∣ t) : seedAt k ∣ Y := by
    have hkMod : 2 * k % 4 = 2 := by
      have hOdd := Nat.odd_iff.mp hkOdd
      omega
    have h122 : 122 ∣ 1 + (11 : ℕ) ^ (2 * k) := by
      rw [Nat.add_comm 1]
      exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
        (pow_add_one_dvd_of_odd_index (a := 11) hkMod (by decide : Odd 1) (one_dvd _))
    have hkE : k ∣ e := heDouble ▸ hkDvd.mul_left 2
    have hRaw : 1 + (11 : ℕ) ^ (2 * k) ∣ 1 + 11 ^ e := by
      simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 hkOdd hkE
    exact Nat.div_dvd_div h122 hRaw
  have supplier {k : ℕ} (hkOdd : Odd k) (hkDvd : k ∣ t) (hkLo : 191 ≤ k) :
      ∃ a ∈ E, a ∣ seedAt k := by
    let U := T.filter (fun p => p ∣ seedAt k)
    have hkd := block_dvd hkOdd hkDvd
    have hSeedLo := seed_at_lower hkLo
    by_contra! hNone
    have hUS : U ⊆ S := by
      intro a ha
      obtain ⟨haT,haDvd⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨haT,le_of_not_gt fun haG => ?_⟩
      have haE : a ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haT,haG⟩,haDvd.trans hkd⟩
      exact hNone a haE haDvd
    have hBlockProd : (∏ p ∈ U, p) = seedAt k :=
      prime_divisor_filter_product_eq hPrime (hkd.trans hYDiv)
    have hBound : (∏ p ∈ U, p) ≤ 10 ^ 361 :=
      (Finset.prod_le_prod_of_subset_of_one_le' hUS
        (fun a ha _ => (hPrime a (Finset.mem_filter.mp ha).1).pos)).trans hSmallProd
    exact hSeedLo.not_ge (hBlockProd ▸ hBound)
  obtain ⟨a,haE,haDiv⟩ := supplier hiOdd hiDvd hiLo
  have haCap : a ≤ seedAt i := Nat.le_of_dvd (Nat.zero_lt_of_lt (seed_at_lower hiLo)) haDiv
  by_cases hSquareIndex : t ∈ squareHalfIndices
  · refine ⟨{a},Finset.singleton_subset_iff.mpr haE,?_,?_⟩
    · simp only [hSquareIndex,if_true,Finset.card_singleton]
    · rw [Finset.prod_singleton]
      exact (haCap.trans (seed_at_le_pow i)).trans (seed_power_le_3010 (by omega))
  have hij : i ≠ j := fun hEq => hSquareIndex (hSquare hEq)
  obtain ⟨b',hbE,hbDiv⟩ := supplier hjOdd hjDvd hjLo
  have hbCap : b' ≤ seedAt j := Nat.le_of_dvd (Nat.zero_lt_of_lt (seed_at_lower hjLo)) hbDiv
  have hNe : a ≠ b' := by
    intro hEq
    have haOne := Nat.dvd_gcd haDiv (hEq.symm ▸ hbDiv)
    rw [(hCoprime hij).gcd_eq_one] at haOne
    have haHi : 10 ^ 45 < a := (Finset.mem_filter.mp (Finset.mem_filter.mp haE).1).2
    have haIsOne := Nat.dvd_one.mp haOne
    omega
  refine ⟨{a,b'},Finset.insert_subset haE (Finset.singleton_subset_iff.mpr hbE),?_,?_⟩
  · simp [hSquareIndex,hNe]
  · rw [Finset.prod_insert (by simpa using hNe),Finset.prod_singleton]
    calc
      _ ≤ seedAt i * seedAt j := Nat.mul_le_mul haCap hbCap
      _ ≤ (11 : ℕ) ^ (2 * i) * 11 ^ (2 * j) :=
        Nat.mul_le_mul (seed_at_le_pow i) (seed_at_le_pow j)
      _ = (11 : ℕ) ^ (2 * (i + j)) := by rw [Nat.mul_add, pow_add]
      _ ≤ _ := seed_power_le_3010 hIndexSum

/-- The short seed blocks supply one bounded large factor in a square case
and two distinct bounded large factors in a nonsquare case. -/
theorem core45_composite_eleven_small_factor_subset_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → 8 ≤ G.card → ¬ t.Prime →
      ∃ F ⊆ E, F.card = (if t ∈ squareHalfIndices then 1 else 2) ∧
        (∏ p ∈ F, p) ≤ (10 : ℕ) ^ 5400 := by
  intro P T G t Y E hCount hEightLo hComp
  obtain ⟨F,hFE,hFCard,hFProd⟩ :=
    core45_composite_eleven_small_factor_subset_le_3010_at_twenty
      h hS hm4 he4 hb hCore hCount hEightLo hComp
  exact ⟨F,hFE,hFCard,hFProd.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩

/-- In the eight- and nine-large profiles, a composite eleven half-index
requires two large eleven-seed factors, and a nonsquare requires three. -/
theorem core45_composite_eleven_large_support_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → 8 ≤ G.card → ¬ t.Prime →
      2 ≤ E.card ∧ (t ∉ squareHalfIndices → 3 ≤ E.card) := by
  intro P T G t Y E hCount hEightLo hComp
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Z := S.filter (fun p => p ∣ Y)
  let e := n.factorization 11
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have heDouble : 2 * t = e := by dsimp only [t, e]; omega
  have hSmallProd : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 361 :=
    core45_small_exterior_product_le_at_twenty_of_eight_large h hS hm4 he4 hb hCore hCount hEightLo
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hZProd : (∏ p ∈ Z, p) ≤ 10 ^ 361 :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun a ha _ => (hPrime a (Finset.mem_filter.mp ha).1).pos)).trans hSmallProd
  have hDisjoint : Disjoint Z E := Finset.disjoint_left.mpr fun a haZ haE =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp haE).1).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_filter.mp haZ).1).2
  have hUnion : Z ∪ E = T.filter (fun p => p ∣ Y) := by
    ext p
    simp only [Z,E,S,G,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨⟨hpT,_⟩,hpY⟩ | ⟨⟨hpT,_⟩,hpY⟩) <;> exact ⟨hpT,hpY⟩
    · rintro ⟨hpT,hpY⟩
      rcases le_or_gt p ((10 : ℕ) ^ 45) with hLo | hHi
      · exact Or.inl ⟨⟨hpT,hLo⟩,hpY⟩
      · exact Or.inr ⟨⟨hpT,hHi⟩,hpY⟩
  have hYProd : (∏ p ∈ Z, p) * (∏ p ∈ E, p) = Y := by
    rw [← Finset.prod_union hDisjoint, hUnion]
    exact prime_divisor_filter_product_eq hPrime hYDiv
  have hYLarge : (10 : ℕ) ^ 5761 < Y := by
    have htLo := (composite_eleven_half_indices_at_twenty_range t ht).1
    have hY : Y = seedAt t := by change (1 + 11 ^ e) / 122 = seedAt t; rw [seedAt, heDouble]
    rw [hY]
    exact (by decide +kernel : (10 : ℕ) ^ 5761 < seedAt 3000).trans_le (seed_at_mono (by omega))
  obtain ⟨F,hFE,hFCard,hFProd⟩ :=
    core45_composite_eleven_small_factor_subset_at_twenty h hS hm4 he4 hb hCore hCount hEightLo hComp
  have reject_small_support (hE : E.card ≤ F.card) : False := by
    have hEq : F = E := Finset.eq_of_subset_of_card_le hFE hE
    rw [hEq] at hFProd
    have hBound : Y ≤ (10 : ℕ) ^ 5761 :=
      hYProd ▸ (Nat.mul_le_mul hZProd hFProd).trans_eq (pow_add (10 : ℕ) 361 5400).symm
    exact hYLarge.not_ge hBound
  have hFPos : 1 ≤ F.card := by split at hFCard <;> omega
  refine ⟨?_,fun hNotSquare => ?_⟩
  · by_contra! hFew
    exact reject_small_support (by omega)
  · rw [if_neg hNotSquare] at hFCard
    by_contra! hFew
    exact reject_small_support (by omega)

/-- With eight large exteriors, the composite cases require three
large eleven-seed factors and lie in the seven-value sublist. -/
theorem core45_eight_large_composite_eleven_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 8 → ¬ t.Prime → 3 ≤ E.card ∧
      t ∈ ({80029,80867,81253,86657,96073,115937,124871} : Finset ℕ) ∧
      (E.card = 3 → t ≠ 124871) := by
  intro P T G t E hCount hEight hComp
  let e := n.factorization 11
  have heDouble : 2 * t = e := by dsimp only [t,e]; omega
  obtain ⟨_,_,hELo,hEHi,heBound,_⟩ :=
    core45_eight_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hEight
  change 1 ≤ E.card at hELo
  change E.card ≤ 5 at hEHi
  change e ≤ eightLargeElevenCap true E.card at heBound
  have hCap : eightLargeElevenCap true E.card ≤ 266262 := by
    have hCases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 ∨ E.card = 4 ∨ E.card = 5 := by omega
    rcases hCases with hE | hE | hE | hE | hE <;> rw [hE] <;> decide
  have heHi : e ≤ 266262 := heBound.trans hCap
  have ht : t ∈ compositeElevenHalfIndicesAtTwenty :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have hNotSquare : t ∉ squareHalfIndices := by
    intro hSquare
    simp only [squareHalfIndices,Finset.mem_insert,Finset.mem_singleton] at hSquare
    omega
  have hThree := (core45_composite_eleven_large_support_at_twenty
    h hS hm4 he4 hb hCore hCount hEight.ge hComp).2 hNotSquare
  refine ⟨hThree,composite_eleven_half_indices_at_eight_cases ht (by omega),?_⟩
  intro hE htEq
  rw [hE] at heBound
  change e ≤ 240530 at heBound
  omega

/-- With nine large exteriors and two large eleven-seed factors, the
composite cases are the two short squares. -/
theorem core45_nine_large_two_eleven_composite_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → ¬ t.Prime →
      t = 175561 ∨ t = 177241 := by
  intro P T G t E hCount hNine hE hComp
  let e := n.factorization 11
  have heDouble : 2 * t = e := by dsimp only [t,e]; omega
  have hGLo : 8 ≤ G.card := by omega
  have hSquare : t ∈ squareHalfIndices := by
    by_contra hNotSquare
    have hThree := (core45_composite_eleven_large_support_at_twenty
      h hS hm4 he4 hb hCore hCount hGLo hComp).2 hNotSquare
    change 3 ≤ E.card at hThree
    omega
  obtain ⟨_,_,_,heBound,_⟩ :=
    core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine,hE] at heBound
  change e ≤ 379078 at heBound
  exact square_half_index_cases_under_379078 hSquare (heDouble.symm ▸ heBound)

#print axioms core45_small_exterior_product_le_at_twenty_of_eight_large
#print axioms core45_composite_eleven_small_factor_subset_le_3010_at_twenty
#print axioms core45_composite_eleven_small_factor_subset_at_twenty
#print axioms core45_composite_eleven_large_support_at_twenty
#print axioms core45_eight_large_composite_eleven_cases_at_twenty
#print axioms core45_nine_large_two_eleven_composite_cases_at_twenty

end OMA.Erdos1052Z11CompositeElevenLargeSupportAtTwenty
