import Erdos1052Z11NearSixLargeEightSmallWeight
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearSixLargeShortElevenBinaryRefinement
import Erdos1052Z11SeedSuccessorInjection
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeShortSeedPacking

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeList)
open OMA.Erdos1052Z11NearSevenCatalogData (near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearEightCatalogData (near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearMinimumAfterCore45 (near_minimum_cases)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearSixthShortSeedExclusions (nearSixthShortSeedIndices)
open OMA.Erdos1052Z11NearSixLargeEightSmallWeight (core45_near_six_large_eight_small_weight_at_twenty)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport
  (near_seven_catalogued_prime_mem_six near_last_small_check_of_supported_shape
    near_eighth_candidate_mem_of_catalogued_minimum)
open OMA.Erdos1052Z11NearSixLargeShortElevenBinaryRefinement (core45_near_six_large_short_eleven_binary_cases)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases (shortElevenBinaryPairsNear)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion (near_eighteen_prefix_prime_not_dvd_binary)
open OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion (near_prefix_prime_not_dvd_eleven)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor_of_factors)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (not_dvd_either_seed_of_last_small_check)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11SeedSuccessorInjection (seed_tail_count_le_complement)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private index_data from Erdos1052Z11NearSixthShortSeedExclusions

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

private theorem short_indices_checked {e s : ℕ} (hPair : (e, s) ∈ shortElevenBinaryPairsNear) :
    s ∈ nearEighteenBinaryHalfIndices ∧ s.Prime ∧
      191 ≤ e / 2 ∧ e / 2 ≤ 62317 ∧ (e / 2).Prime :=
  by
    have hChecked : shortElevenBinaryPairsNear.all (fun row =>
        decide (row.2 ∈ nearEighteenBinaryHalfIndices ∧
          (2, row.2) ∈ nearSixthShortSeedIndices ∧ (11, row.1 / 2) ∈ nearSixthShortSeedIndices ∧
          191 ≤ row.1 / 2 ∧ row.1 / 2 ≤ 62317)) = true := by
      decide +kernel
    obtain ⟨hsMem, hs, ht, htLo, htHi⟩ :=
      of_decide_eq_true (List.all_eq_true.mp hChecked (e, s) hPair)
    exact ⟨hsMem, (index_data hs).2.1, htLo, htHi, (index_data ht).2.1⟩

/-- The verified seed indices let the eighth small exterior avoid both
seeds and force each small seed factor to supply a further small exterior. -/
theorem core45_near_six_large_eighth_and_seed_packing_of_indices {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → m / 2 ∈ nearEighteenBinaryHalfIndices → (m / 2).Prime →
    191 ≤ e / 2 → e / 2 ≤ 62317 → (e / 2).Prime →
      ∃ U ⊆ S, U.card = 8 ∧ c ∈ U ∧ (∀ p ∈ U, p < 1191 * 10 ^ 27) ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 577 ∧
        (∀ x ∈ K, ∃ d ∈ S \ U, d ∣ x + 1) ∧ 2 * K.card ≤ (S \ U).card ∧ K.card ≤ 3 ∧
        (3 ≤ K.card → (S \ U).card = 6 ∧ ∀ d ∈ (S \ U) \ K, ∃ x ∈ K, d ∣ x + 1) := by
  intro P T S G m e X Y K hCount hG hsMem hsPrime htLo htHi htPrime
  let C := coreWith2179742219647188991 b
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨A, hAS, hACard, hcA, hAHi, _, hForm, v, hv, hvHi, hvMin, hWeight⟩ :=
    core45_near_six_large_eight_small_weight_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hAT : A ⊆ T := hAS.trans hST
  have hAP : A ⊆ P := hAT.trans Finset.sdiff_subset
  let V := A.erase c
  let U := insert v A
  have hvS := (Finset.mem_sdiff.mp hv).1
  have hvNotA := (Finset.mem_sdiff.mp hv).2
  have hvT := hST hvS
  obtain ⟨hvP, hvC⟩ := Finset.mem_sdiff.mp hvT
  have hUS : U ⊆ S := Finset.insert_subset hvS hAS
  have hUT := hUS.trans hST
  have hcU : c ∈ U := Finset.mem_insert_of_mem hcA
  have hUCard : U.card = 8 := by rw [Finset.card_insert_of_notMem hvNotA, hACard]
  have hUHi (p : ℕ) (hp : p ∈ U) : p < 1191 * 10 ^ 27 := by
    rcases Finset.mem_insert.mp hp with rfl | hx
    · exact hvHi
    · exact (hAHi p hx).trans (by decide +kernel)
  have hCatA (p : ℕ) (hp : p ∈ A) : p = c ∨ p ∈ nearSixPrimeList :=
    near_seven_catalogued_prime_mem_six hb hc (hP p (hAP hp)).1 (hAHi p hp) (hForm p hp)
  have hCatV (p : ℕ) (hp : p ∈ V) : p ∈ nearSixPrimeList :=
    (hCatA p (Finset.mem_of_mem_erase hp)).resolve_left (Finset.ne_of_mem_erase hp)
  have hD : insert c C ⊆ P := Finset.insert_subset (hAP hcA) hCP
  have hV : V ⊆ P \ insert c C := by
    intro p hp
    obtain ⟨hpNe, hpA⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hAT hpA)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun h => (Finset.mem_insert.mp h).elim hpNe hpC⟩
  have hJoin : insert c C ∪ V = C ∪ A := by
    rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hcA]
  have hvD : v ∈ P \ insert c C :=
    Finset.mem_sdiff.mpr ⟨hvP, fun h =>
      (Finset.mem_insert.mp h).elim (fun e => hvNotA (e.symm ▸ hcA)) hvC⟩
  obtain ⟨p, _, _, hpMem, hpMin⟩ := near_minimum_cases h hS hm4 he4 hb hCore hc hcD
  have hvLo := (near_first_candidate_floor hb hc hpMem).trans (hpMin v hvD)
  have hvNext : v ∈ P \ (insert c C ∪ V) := by
    rw [hJoin]
    exact Finset.mem_sdiff.mpr ⟨hvP, fun h => (Finset.mem_union.mp h).elim hvC hvNotA⟩
  have hvLeast (p : ℕ) (hp : p ∈ P \ (insert c C ∪ V)) : v ≤ p := by
    rw [hJoin] at hp
    obtain ⟨hpP, hpCA⟩ := Finset.mem_sdiff.mp hp
    exact hvMin p (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hpP, fun hpC => hpCA (Finset.mem_union_left _ hpC)⟩,
        fun hpA => hpCA (Finset.mem_union_right _ hpA)⟩)
  have hvCat := near_eighth_candidate_mem_of_catalogued_minimum
    hP E hm4 he4 hb hc hD hV hCatV hvNext hvLeast hvLo hvHi
  have hCatalog (p : ℕ) (hp : p ∈ U) : p ∈ closePrimes ∨ p ∈ nearNinePrimeList := by
    rcases Finset.mem_insert.mp hp with rfl | hpA
    · exact Or.inr (near_eight_prime_list_subset_nine p (near_seven_prime_list_subset_eight p hvCat))
    · rcases hCatA p hpA with rfl | hpSix
      · exact Or.inl hc
      · exact Or.inr (near_eight_prime_list_subset_nine p
          (near_seven_prime_list_subset_eight p (near_six_prime_list_subset_seven p hpSix)))
  let R := S \ U
  have hRP : R ⊆ P := Finset.sdiff_subset.trans (hST.trans Finset.sdiff_subset : S ⊆ P)
  have hR11 : 11 ∉ R := fun hp => by
    have hIn := hRP hp
    simp [P] at hIn
  have hsOdd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have hm : 2 * (m / 2) = m := by omega
  have he : 2 * (e / 2) = e := by omega
  have h5 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hXRaw {p : ℕ} (hp : p ∣ X) : p ∣ 2 ^ m + 1 :=
    hp.trans (Nat.div_dvd_of_dvd h5)
  have hYRaw {p : ℕ} (hp : p ∣ Y) : p ∣ 1 + 11 ^ e :=
    hp.trans (Nat.div_dvd_of_dvd h122)
  have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
    have hPrime := (hP p (Finset.sdiff_subset (hUT hp))).1
    have hBinary := near_eighteen_prefix_prime_not_dvd_binary (hCatalog p hp) hsMem hPrime hsPrime hsOdd
    have hEleven := near_prefix_prime_not_dvd_eleven hPrime (hCatalog p hp) htLo htHi (Or.inl htPrime)
    rw [hm] at hBinary
    rw [he] at hEleven
    exact ⟨fun hpX => hBinary (hXRaw hpX), fun hpY => hEleven (hYRaw hpY)⟩
  have hNo (x : ℕ) (hx : x ∈ R)
      (hFactors : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ x + 1 → p ∈ C ∪ U) :
      ¬ (x ∣ X ∨ x ∣ Y) := by
    intro hSeed
    obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxT, hxHi⟩ := Finset.mem_filter.mp hxS
    have hxTU : x ∈ T \ U := Finset.mem_sdiff.mpr ⟨hxT, hxU⟩
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    obtain ⟨j, hj, F, hF, hCard, hEq⟩ := core45_near_last_small_seed_successor_of_factors
      h hS hm4 he4 hb hCore hc hUT hcU hxTU hFactors hxHi (hSeed.imp hXRaw hYRaw)
    have hxPrime := (hP x hxP).1
    have hCheck := near_last_small_check_of_supported_shape hb hc hxPrime hxHi
      (fun d hd => hCatalog d (Finset.mem_of_mem_erase hd)) hj hF hCard hEq
    have hxFloor : exteriorFloor ≤ x :=
      (floor_and_cases_of_balance hP E hm4 he4 hb hCP x hxP hxC).1
    obtain ⟨hB, hE⟩ := not_dvd_either_seed_of_last_small_check hxPrime hxFloor hsOdd
      hsMem htLo htHi (Or.inl htPrime) hCheck
    rw [hm] at hB
    rw [he] at hE
    exact hSeed.elim (fun hx => hB (hXRaw hx)) (fun hx => hE (hYRaw hx))
  have hKR : K ⊆ R := by
    intro x hx
    obtain ⟨hxS, hxSeed⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxS, fun hxU => hxSeed.elim (hUNo x hxU).1 (hUNo x hxU).2⟩
  have hK : K = R.filter (fun x => x ∣ X ∨ x ∣ Y) := by
    apply Finset.Subset.antisymm
    · intro x hx
      exact Finset.mem_filter.mpr ⟨hKR hx, (Finset.mem_filter.mp hx).2⟩
    · intro x hx
      obtain ⟨hxR, hxD⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxR).1, hxD⟩
  have hSupply (x : ℕ) (hx : x ∈ K) : ∃ d ∈ R, d ∣ x + 1 := by
    have hxR := hKR hx
    have hSeed := (Finset.mem_filter.mp hx).2
    have hFactor : ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d ∣ x + 1 ∧ d ∉ C ∪ U := by
      by_contra! hNone
      exact hNo x hxR hNone hSeed
    obtain ⟨d, hd, hd2, hd11, hdDvd, hdOut⟩ := hFactor
    have hxP := hRP hxR
    have hdP := (facts hP (supported_eleven (e := e)) E).1
      d hd hd2 (by simpa only [Finset.mem_singleton] using hd11) x hxP hdDvd
    have hxOdd := Nat.odd_iff.mp ((hP x hxP).1.odd_of_ne_two (hP x hxP).2)
    have hxLe := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hxSucc : x + 1 ≤ 10 ^ 45 := by
      have hEven : (10 : ℕ) ^ 45 % 2 = 0 := by decide +kernel
      omega
    have hdS : d ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hdP, fun hdC => hdOut (Finset.mem_union_left _ hdC)⟩,
        (Nat.le_of_dvd (Nat.succ_pos x) hdDvd).trans hxSucc⟩
    exact ⟨d, Finset.mem_sdiff.mpr ⟨hdS, fun hdA => hdOut (Finset.mem_union_right _ hdA)⟩, hdDvd⟩
  have hPack : 2 * K.card ≤ R.card := by
    rw [hK]
    apply seed_tail_count_le_complement hP E hRP hR11 h5 h122
    intro x hx
    exact hSupply x (hK.symm ▸ hx)
  have hSC : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRC : R.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hUS
  have hCountK : K.card ≤ 3 := by omega
  refine ⟨U, hUS, hUCard, hcU, hUHi, hCatalog, hUNo, hWeight, hSupply, hPack, hCountK, ?_⟩
  intro hKThree
  have hSat : R.card = 6 := by omega
  refine ⟨hSat, ?_⟩
  intro d hd
  obtain ⟨hdR, hdK⟩ := Finset.mem_sdiff.mp hd
  by_contra! hNone
  have hErase : (R.erase d).filter (fun p => p ∣ X ∨ p ∣ Y) = K := by
    rw [hK]
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun hp => ⟨hp.1.2, hp.2⟩
    · intro hp
      refine ⟨⟨?_, hp.1⟩, hp.2⟩
      intro heq
      exact hdK (hK.symm ▸ Finset.mem_filter.mpr (heq ▸ hp))
  have hPackErase := seed_tail_count_le_complement hP E ((Finset.erase_subset d R).trans hRP)
    (fun hd => hR11 (Finset.mem_of_mem_erase hd)) h5 h122 (by
      intro x hx
      have hxK : x ∈ K := hErase ▸ hx
      obtain ⟨p, hp, hpDvd⟩ := hSupply x hxK
      have hpNe : p ≠ d := fun heq => hNone x hxK (heq ▸ hpDvd)
      exact ⟨p, Finset.mem_erase.mpr ⟨hpNe, hp⟩, hpDvd⟩)
  change 2 * ((R.erase d).filter (fun p => p ∣ X ∨ p ∣ Y)).card ≤ (R.erase d).card at hPackErase
  rw [hErase, Finset.card_erase_of_mem hdR, hSat] at hPackErase
  omega

/-- The eighth small exterior avoids both seeds. Every small seed factor
requires a successor divisor outside the first seven small exteriors. -/
theorem core45_near_six_large_short_eleven_eighth_and_seed_packing {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      ∃ U ⊆ S, U.card = 8 ∧ c ∈ U ∧ (∀ p ∈ U, p < 1191 * 10 ^ 27) ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 577 ∧
        (∀ x ∈ K, ∃ d ∈ S \ U, d ∣ x + 1) ∧ 2 * K.card ≤ (S \ U).card ∧ K.card ≤ 3 ∧
        (3 ≤ K.card → (S \ U).card = 6 ∧ ∀ d ∈ (S \ U) \ K, ∃ x ∈ K, d ∣ x + 1) := by
  intro P T S G m e X Y K hCount hG heHi
  have hPair := (core45_near_six_large_short_eleven_binary_cases
    h hS hm4 he4 hb hCore hc hcD hCount hG heHi).2
  obtain ⟨hsMem, hsPrime, htLo, htHi, htPrime⟩ := short_indices_checked hPair
  exact core45_near_six_large_eighth_and_seed_packing_of_indices h hS hm4 he4 hb hCore
    hc hcD hCount hG hsMem hsPrime htLo htHi htPrime

#print axioms core45_near_six_large_eighth_and_seed_packing_of_indices
#print axioms core45_near_six_large_short_eleven_eighth_and_seed_packing

end OMA.Erdos1052Z11NearSixLargeShortSeedPacking
