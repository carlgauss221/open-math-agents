import Erdos1052Z11NearSmallElevenProductAtTwenty
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11FarEighteenElevenHalfCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeElevenCompositeCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty
  (core45_far_nine_small_exteriors_catalog small_seed_product_le_of_avoiding_prefix)
open OMA.Erdos1052Z11NearFiveElevenOrderChecks
  (near_five_catalog_gt_122 near_five_catalog_eleven_not_dvd)
open OMA.Erdos1052Z11NearSmallElevenProductAtTwenty (core45_near_six_small_exteriors_catalog)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 2200

private theorem small_card_le_fourteen {T : Finset ℕ}
    (hCount : T.card ≤ 20) (hBig : (T.filter (fun p => 10 ^ 45 < p)).card = 6) :
    (T.filter (fun p => p ≤ 10 ^ 45)).card ≤ 14 := by
  have hPartition : (T.filter (fun p => p ≤ (10 : ℕ) ^ 45)).card +
      (T.filter (fun p => (10 : ℕ) ^ 45 < p)).card = T.card := by
    simpa only [not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  omega

private theorem short_eleven_seed_bounds {i : ℕ} (hi : i = 191 ∨ i = 193) :
    10 ^ 360 < (1 + (11 : ℕ) ^ (2 * i)) / 122 ∧
      (1 + (11 : ℕ) ^ (2 * i)) / 122 < 10 ^ 405 := by
  rcases hi with rfl | rfl <;> decide +kernel

/-- Each short eleven seed whose index divides the half-exponent has a large
prime divisor among the exterior factors of the full eleven seed. -/
theorem core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen {n b i : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    (T.filter (fun p => p ≤ 10 ^ 45)).card ≤ 14 → i = 191 ∨ i = 193 → i ∣ n.factorization 11 / 2 →
      ∃ p ∈ E, p ∣ (1 + 11 ^ (2 * i)) / 122 := by
  intro P T G Y E hSmallCard hi hiDvd
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y₀ := (1 + (11 : ℕ) ^ (2 * i)) / 122
  let e := n.factorization 11
  change e % 4 = 2 at he4
  change i ∣ e / 2 at hiDvd
  have heEq : 2 * (e / 2) = e := by omega
  have hiOdd : Odd i := by rcases hi with rfl | rfl <;> decide
  have hiPrime : i.Prime := by rcases hi with rfl | rfl <;> decide
  have hiLo : 191 ≤ i := by omega
  have hiHi : i ≤ 193 := by omega
  have hiExp : (2 * i) % 4 = 2 := by omega
  have hiRaw : 1 + (11 : ℕ) ^ (2 * i) ∣ 1 + 11 ^ e := by
    have hiDvdE : i ∣ e := heEq ▸ hiDvd.mul_left 2
    simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 hiOdd hiDvdE
  have hi122 : 122 ∣ 1 + (11 : ℕ) ^ (2 * i) := by rcases hi with rfl | rfl <;> decide +kernel
  have hShortDiv : Y₀ ∣ Y := Nat.div_dvd_div hi122 hiRaw
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hShortProduct : (∏ p ∈ T.filter (fun p => p ∣ Y₀), p) = Y₀ :=
    prime_divisor_filter_product_eq hPrime (hShortDiv.trans hYDiv)
  by_contra hNo
  have hShortSupport : T.filter (fun p => p ∣ Y₀) = S.filter (fun p => p ∣ Y₀) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpY₀⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, ?_⟩, hpY₀⟩
      by_contra! hpLarge
      have hpE : p ∈ E :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpY₀.trans hShortDiv⟩
      exact hNo ⟨p, hpE, hpY₀⟩
    · intro hp
      obtain ⟨hpS, hpY₀⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1, hpY₀⟩
  change S.card ≤ 14 at hSmallCard
  have hSmall (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
  have avoidSeed {p : ℕ} (hpS : p ∈ S) (hpBig : 122 < p)
      (hCheck : 4 * i ∣ p - 1 → ¬ p ∣ 1 + 11 ^ (2 * i)) : ¬ p ∣ Y₀ := by
    intro hDvd
    have hpPrime := hPrime p (Finset.mem_filter.mp hpS).1
    have hpRaw := (eleven_normalized_dvd_iff hiExp hpPrime hpBig).mp hDvd
    exact hCheck (four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime (by omega)
      hiPrime hiOdd hpRaw) hpRaw
  have rejectPrefix {U : Finset ℕ} (hUS : U ⊆ S) (hLarge : 6 ≤ U.card)
      (hAvoid : ∀ p ∈ U, ¬ p ∣ Y₀) : False := by
    have hProd := small_seed_product_le_of_avoiding_prefix (k := 8) hUS (by omega) hSmall hAvoid
    rw [← hShortSupport, hShortProduct] at hProd
    exact (short_eleven_seed_bounds hi).1.not_ge hProd
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨U, hUS, hUCard, hCat⟩ := core45_near_six_small_exteriors_catalog h hS hm4 he4 hb hCore hc hcD
    refine rejectPrefix hUS (by omega) ?_
    intro p hp
    have hpCat := hCat p hp
    exact avoidSeed (hUS hp) (near_five_catalog_gt_122 hb hc hpCat)
      (near_five_catalog_eleven_not_dvd hb hc hpCat hiPrime hiLo (hiHi.trans (by decide)))
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hUCard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
    have hFloor : farNinePrimeList.all (fun p => decide ((122 : ℕ) < p)) = true := by decide +kernel
    refine rejectPrefix hUS (by omega) ?_
    intro p hp
    have hpCat := hCat p hp
    refine avoidSeed (hUS hp) (of_decide_eq_true (List.all_eq_true.mp hFloor p hpCat)) ?_
    intro hpOrder hpRaw
    exact far_nine_prime_eleven_not_dvd p hpCat i hiPrime hiLo (hiHi.trans_lt (by decide))
      hpOrder (by simpa only [Nat.add_comm] using hpRaw)

theorem core45_short_eleven_seed_has_large_support_at_six_large {n b i : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 → i = 191 ∨ i = 193 → i ∣ n.factorization 11 / 2 →
      ∃ p ∈ E, p ∣ (1 + 11 ^ (2 * i)) / 122 := by
  intro P T G Y E hCount hG hi hiDvd
  exact core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen h hS hm4 he4 hb hCore
    (small_card_le_fourteen hCount hG) hi hiDvd

private theorem product_le_power_of_card {F : Finset ℕ} {B k : ℕ}
    (hB : 0 < B) (hSize : F.card ≤ k) (hCap : ∀ p ∈ F, p ≤ B) :
    (∏ p ∈ F, p) ≤ B ^ k := calc
  _ ≤ ∏ _p ∈ F, B := Finset.prod_le_prod' hCap
  _ = B ^ F.card := Finset.prod_const _
  _ ≤ B ^ k := Nat.pow_le_pow_right hB hSize

/-- The mixed composite index needs more than two large eleven factors, and
any composite index needs more than one. -/
theorem core45_eleven_composite_cases_of_small_card_le_fourteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    (T.filter (fun p => p ≤ 10 ^ 45)).card ≤ 14 →
    ((e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2) →
      (e / 2 = 191 * 193 → 3 ≤ E.card) ∧ (E.card = 1 → (e / 2).Prime) := by
  intro P T G e Y E hSize htCases
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Z := S.filter (fun p => p ∣ Y)
  have hZCard : Z.card ≤ 14 := (Finset.card_filter_le _ _).trans hSize
  have hZCap (p : ℕ) (hp : p ∈ Z) : p ≤ 10 ^ 45 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hZProd : (∏ p ∈ Z, p) ≤ 10 ^ 630 := calc
    _ ≤ ((10 : ℕ) ^ 45) ^ 14 := product_le_power_of_card (by decide) hZCard hZCap
    _ = _ := (pow_mul (10 : ℕ) 45 14).symm
  have hDisj : Disjoint Z E := Finset.disjoint_left.mpr fun p hpZ hpE =>
    (Nat.not_lt_of_ge (hZCap p hpZ)) (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2
  have hUnion : Z ∪ E = T.filter (fun p => p ∣ Y) := by
    ext p
    simp only [Z, E, G, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hpT, _⟩, hpY⟩ | ⟨⟨hpT, _⟩, hpY⟩) <;> exact ⟨hpT, hpY⟩
    · rintro ⟨hpT, hpY⟩
      rcases le_or_gt p ((10 : ℕ) ^ 45) with hp | hp
      · exact Or.inl ⟨⟨hpT, hp⟩, hpY⟩
      · exact Or.inr ⟨⟨hpT, hp⟩, hpY⟩
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hYProd : (∏ p ∈ Z, p) * (∏ p ∈ E, p) = Y := by
    rw [← Finset.prod_union hDisj, hUnion]
    exact prime_divisor_filter_product_eq (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1) hYDiv
  have rejectCap (hE : E.card ≤ 2) (heLarge : 2000 ≤ e) (hECap : ∀ p ∈ E, p ≤ 10 ^ 405) : False := by
    have hEProd : (∏ p ∈ E, p) ≤ 10 ^ 810 := calc
      _ ≤ ((10 : ℕ) ^ 405) ^ 2 := product_le_power_of_card (by decide) hE hECap
      _ = _ := (pow_mul (10 : ℕ) 405 2).symm
    have hCap : Y ≤ 10 ^ 1440 := calc
      _ = (∏ p ∈ Z, p) * (∏ p ∈ E, p) := hYProd.symm
      _ ≤ (10 : ℕ) ^ 630 * 10 ^ 810 := Nat.mul_le_mul hZProd hEProd
      _ = _ := (pow_add (10 : ℕ) 630 810).symm
    have hMono : (1 + (11 : ℕ) ^ 2000) / 122 ≤ Y := Nat.div_le_div_right
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heLarge) 1)
    exact ((by decide +kernel : (10 : ℕ) ^ 1440 < (1 + 11 ^ 2000) / 122).trans_le hMono).not_ge hCap
  have hSupplier {i : ℕ} (hi : i = 191 ∨ i = 193) (hiDiv : i ∣ e / 2) :
      ∃ p ∈ E, p ∣ (1 + 11 ^ (2 * i)) / 122 ∧ p ≤ 10 ^ 405 := by
    obtain ⟨p, hpE, hpDiv⟩ :=
      core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen h hS hm4 he4 hb hCore hSize hi hiDiv
    have hpCap := Nat.le_of_dvd (Nat.zero_lt_of_lt (short_eleven_seed_bounds hi).1) hpDiv
    exact ⟨p, hpE, hpDiv, hpCap.trans (short_eleven_seed_bounds hi).2.le⟩
  have hMixedCount : e / 2 = 191 * 193 → 3 ≤ E.card := by
    intro ht
    by_contra! hFew
    have hE : E.card ≤ 2 := by omega
    obtain ⟨p, hpE, hpDiv, hpCap⟩ := hSupplier (Or.inl rfl : 191 = 191 ∨ 191 = 193) (by rw [ht]; decide)
    obtain ⟨q, hqE, hqDiv, hqCap⟩ := hSupplier (Or.inr rfl : 193 = 191 ∨ 193 = 193) (by rw [ht]; decide)
    have hNe : p ≠ q := by
      intro hEq
      subst q
      have hGcd : ((1 + (11 : ℕ) ^ (2 * 191)) / 122).gcd ((1 + 11 ^ (2 * 193)) / 122) = 1 := by
        decide +kernel
      have hpOne := Nat.dvd_gcd hpDiv hqDiv
      rw [hGcd] at hpOne
      have hpLarge := (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2
      have hpEq := Nat.dvd_one.mp hpOne
      omega
    have hPairSubset : ({p, q} : Finset ℕ) ⊆ E :=
      Finset.insert_subset_iff.mpr ⟨hpE, Finset.singleton_subset_iff.mpr hqE⟩
    have hPairCard : ({p, q} : Finset ℕ).card = 2 := by simp [hNe]
    have hPair : E = {p, q} := (Finset.eq_of_subset_of_card_le hPairSubset (hE.trans hPairCard.ge)).symm
    have heLarge : 2000 ≤ e := by omega
    apply rejectCap hE heLarge
    intro z hz
    rw [hPair] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hpCap
    · exact hqCap
  refine ⟨hMixedCount, ?_⟩
  intro hOne
  have rejectSquare {i : ℕ} (hi : i = 191 ∨ i = 193) (ht : e / 2 = i ^ 2) : False := by
    have heLarge : 2000 ≤ e := by
      rcases hi with rfl | rfl <;> omega
    have hiDiv : i ∣ e / 2 := by rw [ht, pow_two]; exact dvd_mul_right i i
    obtain ⟨p, hpE, _, hpCap⟩ := hSupplier hi hiDiv
    have hSingleton : E = {p} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpE)
      (by simp [hOne])).symm
    apply rejectCap (by omega) heLarge
    intro q hq
    rw [hSingleton, Finset.mem_singleton] at hq
    exact hq ▸ hpCap
  rcases htCases with ht | ht | ht | ht
  · exact ht
  · exact (rejectSquare (Or.inl rfl) ht).elim
  · have hThree := hMixedCount ht
    omega
  · exact (rejectSquare (Or.inr rfl) ht).elim

theorem core45_six_large_eleven_composite_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 → E.card ≤ 2 →
      e / 2 ≠ 191 * 193 ∧ (E.card = 1 → (e / 2).Prime) := by
  intro P T G e Y E hCount hG hE
  have heHi := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).2.2
  change e ≤ 86038 at heHi
  have heCut : e < 122779 := by omega
  obtain ⟨_, htCases⟩ := core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore heCut
  obtain ⟨hMixed, hPrime⟩ := core45_eleven_composite_cases_of_small_card_le_fourteen h hS hm4 he4 hb hCore
    (small_card_le_fourteen hCount hG) htCases
  refine ⟨fun ht => ?_, hPrime⟩
  have hThree : 3 ≤ E.card := hMixed ht
  omega

#print axioms core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen
#print axioms core45_eleven_composite_cases_of_small_card_le_fourteen
#print axioms core45_short_eleven_seed_has_large_support_at_six_large
#print axioms core45_six_large_eleven_composite_cases

end OMA.Erdos1052Z11SixLargeElevenCompositeCases
