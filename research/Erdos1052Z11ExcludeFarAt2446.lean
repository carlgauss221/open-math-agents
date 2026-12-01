import Erdos1052Z11FarSmallTailWeightsAt2446
import Erdos1052Z11FarHeavySmallSuccessorAt2446
import Erdos1052Z11FarLightSmallSuccessorAt2446
import Erdos1052Z11FarHeavySmallSeedAt2446
import Erdos1052Z11FarLightSmallSupplierAt2446
import Erdos1052Z11FarSmallSeedShapesAt2446
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeFarAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarSmallTailWeightsAt2446
open OMA.Erdos1052Z11FarHeavySmallSuccessorAt2446 (core45_far_heavy_small_successor)
open OMA.Erdos1052Z11FarLightSmallSuccessorAt2446 (core45_far_light_small_successor)
open OMA.Erdos1052Z11FarHeavySmallSeedAt2446 (far_heavy_small_seed_not_dvd_at_2446)
open OMA.Erdos1052Z11FarLightSmallSupplierAt2446 (far_light_small_supplier_not_dvd_at_2446)
open OMA.Erdos1052Z11FarSmallSeedShapesAt2446
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private small_prime_lt_cut from Erdos1052Z11ExcludeSixLargeThrough1726
open private free from Erdos1052Z11Core45FarSieveData

private theorem prime_not_dvd_own_successor {p : ℕ} (hp : p.Prime) : ¬ p ∣ p + 1 := by
  intro h
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h))

private theorem two_mul_prime_dvd_successor {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : Odd x) (hDiv : p ∣ x + 1) : 2 * p ∣ x + 1 :=
  ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).mul_dvd_of_dvd_of_dvd
    hx.add_one.two_dvd hDiv

private theorem no_other_exterior_of_high_factor {d r x : ℕ}
    (hd : d.Prime) (hr : r.Prime) (hd2 : d ≠ 2) (hr2 : r ≠ 2) (hne : d ≠ r)
    (hx : Odd x) (hxHi : x + 1 ≤ 10 ^ 45)
    (hdLo : 2 ^ 84 - 1 ≤ d) (hrLo : 58922351164924629223 ≤ r)
    (hdDvd : d ∣ x + 1) : ¬ r ∣ x + 1 := by
  intro hrDvd
  have hCoprime : (2 * d).Coprime r := by
    exact (((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).symm.mul_right
      ((Nat.coprime_primes hd hr).mpr hne).symm).symm
  have hProd := hCoprime.mul_dvd_of_dvd_of_dvd (two_mul_prime_dvd_successor hd hd2 hx hdDvd) hrDvd
  have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdLo) hrLo
  exact (by decide +kernel : 10 ^ 45 < 2 * (2 ^ 84 - 1) * 58922351164924629223).not_ge
    (hLower.trans ((Nat.le_of_dvd (Nat.succ_pos x) hProd).trans hxHi))

/-- The two cores with no close prime and the indicated exterior counts cannot
have eleven exponent 2446. The unique small seed factor would need to supply one
of the last two small exteriors, and neither can be supplied by it. -/
theorem core45_far_eleven_exponent_ne_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≠ 2446 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let W (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 → e ≠ 2446
  intro hCount hG he
  obtain ⟨U, hUS, _, hCat, x, p, q, hx, hp, hq, _, _, _, hSPart, hK, hmCases, _, hSum,
    _, hqWeight⟩ := core45_far_small_tail_weights_at_2446 h hS hm4 he4 hb hCore hAbsent he hCount hG
  change U ⊆ S at hUS
  change x ∈ S \ U at hx
  change p ∈ S \ U at hp
  change q ∈ S \ U at hq
  change S = U ∪ {x, p, q} at hSPart
  change K = {x} at hK
  change m = 5314 ∨ m = 5318 at hmCases
  change 167 ≤ W p + W q at hSum
  change 84 ≤ W q at hqWeight
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hpS := (Finset.mem_sdiff.mp hp).1
  have hqS := (Finset.mem_sdiff.mp hq).1
  have hxT := hST hxS
  have hpT := hST hpS
  have hqT := hST hqS
  have hxSeed : x ∣ X ∨ x ∣ Y := (Finset.mem_filter.mp
    (hK.symm ▸ Finset.mem_singleton_self x : x ∈ K)).2
  obtain ⟨hPrimeSupport, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hClosure, _, _, hBinaryOnce, _, _, _, hElevenOnce⟩ :=
    facts hPrimeSupport (supported_eleven (e := e)) E
  have hPrime (d : ℕ) (hd : d ∈ T) : d.Prime ∧ d ≠ 2 :=
    hPrimeSupport d (Finset.mem_sdiff.mp hd).1
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hMod := core45_exterior_mod_three h hS hm4 hb hCore
  have hSmall (d : ℕ) (hd : d ∈ S) : d ≤ 10 ^ 45 := (Finset.mem_filter.mp hd).2
  have hSucc (d : ℕ) (hd : d ∈ S) : d + 1 ≤ 10 ^ 45 := by
    obtain ⟨hdPrime, hdTwo⟩ := hPrime d (hST hd)
    exact Nat.succ_le_of_lt (small_prime_lt_cut hdPrime hdTwo (hSmall d hd))
  have hxOdd := (hPrime x hxT).1.odd_of_ne_two (hPrime x hxT).2
  have hxBig : 122 < x := (by decide +kernel : 122 < 58922351164924629223).trans_le (hFloor x hxT)
  have hxEleven : x ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxT).1).2
  have hxNotDvdPSucc : ¬ x ∣ p + 1 := by
    rcases hxSeed with hxX | hxY
    · exact hBinaryOnce x (hPrime x hxT).1 (hPrime x hxT).2 hxEleven
        ((binary_normalized_dvd_iff hm4 (hPrime x hxT).1 (by omega)).mp hxX) p
        (Finset.mem_sdiff.mp hpT).1
    · exact hElevenOnce x (hPrime x hxT).1 (hPrime x hxT).2 hxEleven
        ((eleven_normalized_dvd_iff he4 (hPrime x hxT).1 hxBig).mp hxY) p
        (Finset.mem_sdiff.mp hpT).1
  obtain ⟨base, t, hIndex, hxOrder, hxRaw⟩ :=
    far_small_seed_divisor_order_at_2446 hm4 he4 he hmCases (hPrime x hxT).1 hxBig hxSeed
  have hFactorCases (d : ℕ) (hd : d ∈ S) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11)
      (hDvd : r ∣ d + 1) : r ∈ C ∨ r ∈ S := by
    have hrP := hClosure r hr hr2 (by simpa using hr11) d (Finset.mem_sdiff.mp (hST hd)).1 hDvd
    by_cases hrC : r ∈ C
    · exact Or.inl hrC
    · have hrHi := (Nat.le_of_dvd (Nat.succ_pos d) hDvd).trans (hSucc d hd)
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrP, hrC⟩, hrHi⟩)
  have hHighUnavailable (d : ℕ) (hd : d ∈ S \ U) (hdWeight : 84 ≤ W d) : ¬ d ∣ x + 1 := by
    intro hdDvd
    have hdS := (Finset.mem_sdiff.mp hd).1
    have hdT := hST hdS
    have hdOutside : d ∈ T \ U := Finset.mem_sdiff.mpr ⟨hdT, (Finset.mem_sdiff.mp hd).2⟩
    have hdLower : 2 ^ 84 - 1 ≤ d := by
      have hPow : 2 ^ W d ∣ d + 1 := pow_padicValNat_dvd
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hdWeight).trans
        (Nat.le_of_dvd (Nat.succ_pos d) hPow)
      omega
    have hFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hrDvd : r ∣ x + 1) :
        r ∈ C ∪ insert d U := by
      rcases hFactorCases x hxS r hr hr2 hr11 hrDvd with hrC | hrS
      · exact Finset.mem_union_left _ hrC
      by_cases hrU : r ∈ U
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hrU)
      by_cases hEq : d = r
      · exact Finset.mem_union_right _ (hEq ▸ Finset.mem_insert_self d U)
      exact (no_other_exterior_of_high_factor (hPrime d hdT).1 hr (hPrime d hdT).2 hr2 hEq
        hxOdd (hSucc x hxS) hdLower (hFloor r (hST hrS)) hdDvd hrDvd).elim
    obtain ⟨hdMax, j, F, hj, hF, hFCard, hdEq⟩ :=
      core45_far_heavy_small_successor h hS hm4 he4 hb hCore hAbsent hdT (hSmall d hdS) hdWeight
    obtain ⟨k, D, hk, hD, hDCard, hxEq⟩ :=
      core45_far_small_seed_successor_shape_of_high_exterior_at_2446 h hS hm4 he4 hb hCore
        hAbsent he hmCases hUS hCat hx hxSeed hdOutside hdDvd hFactors hdLower
    exact far_heavy_small_seed_not_dvd_at_2446 hb hIndex hdWeight hdMax hj hF hFCard
      hdEq (hSmall d hdS) (hMod d hdT) hk hD hDCard hxEq (hSmall x hxS) (hMod x hxT) hxOrder hxRaw
  have hqNotDvdX := hHighUnavailable q hq hqWeight
  obtain ⟨d, hd, hdDvd⟩ :=
    core45_far_small_seed_has_exterior_supplier_at_2446 h hS hm4 he4 hb hCore hAbsent
      he hmCases hUS hCat hx hxSeed
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hd).1,
    (Nat.le_of_dvd (Nat.succ_pos x) hdDvd).trans (hSucc x hxS)⟩
  have hChoice : d = x ∨ d = p ∨ d = q := by
    simpa only [hSPart, Finset.mem_union, (Finset.mem_sdiff.mp hd).2, false_or,
      Finset.mem_insert, Finset.mem_singleton] using hdS
  have hpDvdX : p ∣ x + 1 := by
    rcases hChoice with hEq | hEq | hEq
    · subst d
      exact (prime_not_dvd_own_successor (hPrime x hxT).1 hdDvd).elim
    · simpa only [hEq] using hdDvd
    · exact (hqNotDvdX (hEq ▸ hdDvd)).elim
  have hpWeightHi : W p ≤ 83 := by
    by_contra! hLarge
    exact hHighUnavailable p hp (by omega) hpDvdX
  have hqMax := (core45_far_heavy_small_successor h hS hm4 he4 hb hCore hAbsent
    hqT (hSmall q hqS) hqWeight).1
  have hpWeightLo : 26 ≤ W p := by change W q ≤ 141 at hqMax; omega
  have hpSize := (Nat.le_of_dvd (Nat.succ_pos x)
    (two_mul_prime_dvd_successor (hPrime p hpT).1 (hPrime p hpT).2 hxOdd hpDvdX)).trans (hSucc x hxS)
  have hqNotDvdPSucc := (not_dvd_of_successor_weights
    ((hPrime p hpT).1.odd_of_ne_two (hPrime p hpT).2)
    ((hPrime q hqT).1.odd_of_ne_two (hPrime q hqT).2)
    (hPrime p hpT).1.one_lt (hPrime q hqT).1.one_lt
    (Nat.succ_le_succ (hSmall p hpS)) (Nat.succ_le_succ (hSmall q hqS)) hSum).1
  have hPFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hrDvd : r ∣ p + 1) :
      r ∈ C ∪ U := by
    rcases hFactorCases p hpS r hr hr2 hr11 hrDvd with hrC | hrS
    · exact Finset.mem_union_left _ hrC
    rw [hSPart] at hrS
    rcases Finset.mem_union.mp hrS with hrU | hrTail
    · exact Finset.mem_union_right _ hrU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrTail
    rcases hrTail with hEq | hEq | hEq
    · exact (hxNotDvdPSucc (hEq ▸ hrDvd)).elim
    · exact (prime_not_dvd_own_successor (hPrime p hpT).1 (hEq ▸ hrDvd)).elim
    · exact (hqNotDvdPSucc (hEq ▸ hrDvd)).elim
  have hXFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hrDvd : r ∣ x + 1) :
      r ∈ C ∪ insert p U := by
    rcases hFactorCases x hxS r hr hr2 hr11 hrDvd with hrC | hrS
    · exact Finset.mem_union_left _ hrC
    rw [hSPart] at hrS
    rcases Finset.mem_union.mp hrS with hrU | hrTail
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hrU)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrTail
    rcases hrTail with hEq | hEq | hEq
    · exact (prime_not_dvd_own_successor (hPrime x hxT).1 (hEq ▸ hrDvd)).elim
    · exact Finset.mem_union_right _ (hEq.symm ▸ Finset.mem_insert_self p U)
    · exact (hqNotDvdX (hEq ▸ hrDvd)).elim
  have hpShape := core45_far_light_small_successor h hS hm4 he4 hb hCore hAbsent
    (hUS.trans hST) hCat hpT hpWeightLo (hpSize.trans (Nat.le_succ _)) hPFactors
  have hxShape := core45_far_small_seed_successor_shape_at_2446 h hS hm4 he4 hb hCore hAbsent
    he hmCases hUS hCat hx hxSeed (Finset.mem_sdiff.mpr ⟨hpT, (Finset.mem_sdiff.mp hp).2⟩)
    hpDvdX hXFactors
  have hxShape' : (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 2 ∧
      x + 1 = 2 * 11 ^ j * p * ∏ f ∈ F, f) ∨
      (∃ r ∈ farNinePrimeList, ∃ j : ℕ, x + 1 = 2 * 11 ^ j * p * r) := by
    rcases hxShape with ⟨j, F, _, hF, hCard, hEq⟩ | ⟨r, hr, j, _, hEq⟩
    · exact Or.inl ⟨j, F, hF, hCard, hEq⟩
    · exact Or.inr ⟨r, hr, j, hEq⟩
  exact far_light_small_supplier_not_dvd_at_2446 hb hIndex hpWeightLo hpWeightHi (hFloor p hpT)
    (hpSize.trans (Nat.le_succ _)) (hSmall x hxS) (hMod p hpT) (hMod x hxT) hpShape hxShape'
    hxOrder hxRaw

/-- Once exponent 2446 is excluded the next allowed eleven exponent is 2458. -/
theorem core45_far_eleven_exponent_ge_2458 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2458 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  by_contra! heHi
  obtain ⟨heCases, _⟩ :=
    OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764.core45_single_large_nonseed_cases_below_2764
      h hS hm4 he4 hb hCore (by omega) hCount hG
  have heNe := core45_far_eleven_exponent_ne_2446 h hS hm4 he4 hb hCore hAbsent hCount hG
  omega

#print axioms core45_far_eleven_exponent_ne_2446
#print axioms core45_far_eleven_exponent_ge_2458

end OMA.Erdos1052Z11ExcludeFarAt2446
