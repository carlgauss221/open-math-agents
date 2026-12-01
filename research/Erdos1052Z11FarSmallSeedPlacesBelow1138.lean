import Erdos1052Z11FarSmallElevenProductAtTwenty
import Erdos1052Z11SeedSuccessorInjection
import Erdos1052Z11FarShortElevenCatalogSuccessors
import Erdos1052Z11FarCoreSeedShapeThrough1294
import Erdos1052Z11FarOneSeedShapeThrough1294
import Erdos1052Z11FarTwoSeedShapeThrough1294
import Erdos1052Z11Core45ExteriorParity
import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSmallSeedPlacesBelow1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (far_small_binary_successor_shape_of_factors)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (core45_far_nine_small_exteriors_catalog)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_binary_not_dvd far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294 (farSeedIndicesThrough1294)
open OMA.Erdos1052Z11FarCoreSeedShapeThrough1294 (far_core_seed_shape_not_dvd_through_1294)
open OMA.Erdos1052Z11FarOneSeedShapeThrough1294 (far_one_seed_shape_not_dvd_through_1294)
open OMA.Erdos1052Z11FarTwoSeedShapeThrough1294 (far_two_seed_shape_not_dvd_through_1294)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11SeedSuccessorInjection (seed_tail_count_le_complement)
open OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
  (shortCatalogElevenHalves ShortElevenCatalogMultiplier far_short_eleven_catalog_shape_not_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private theorem small_prime_lt_cut {x : ℕ} (hx : x.Prime) (hxTwo : x ≠ 2)
    (hLe : x ≤ 10 ^ 45) : x < 10 ^ 45 := by
  have hxOdd := Nat.odd_iff.mp (hx.odd_of_ne_two hxTwo)
  have hEven : ((10 : ℕ) ^ 45) % 2 = 0 := by decide +kernel
  omega

private theorem mul_le_cut_of_successor {x j M : ℕ} (hxHi : x + 1 ≤ 10 ^ 45)
    (hEq : x + 1 = 2 * 11 ^ j * M) : 2 * M ≤ 10 ^ 45 := calc
  _ ≤ (2 * 11 ^ j) * M :=
    Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide)))
  _ = x + 1 := hEq.symm
  _ ≤ _ := hxHi

/-- A seed check for the three supported successor forms of a small exterior. -/
def FarRankedSeedShapeCheck (b a t : ℕ) : Prop :=
  ∀ {x j M : ℕ}, 58922351164924629223 ≤ x → x < 10 ^ 45 → 4 * t ∣ x - 1 →
    x + 1 = 2 * 11 ^ j * M → ShortElevenCatalogMultiplier b j M → ¬ x ∣ 1 + a ^ (2 * t)

/-- The earlier six seed rows already check all three successor forms. -/
theorem far_seed_shape_check_through_1294 {a t b : ℕ}
    (hb : b ∈ partners) (hIdx : (a, t) ∈ farSeedIndicesThrough1294) : FarRankedSeedShapeCheck b a t := by
  intro x j M hxLo hxHi hOrder hEq hSupport
  have hxEq : x = 2 * 11 ^ j * M - 1 := by omega
  have hProd := mul_le_cut_of_successor (Nat.succ_le_of_lt hxHi) hEq
  rw [Nat.add_comm 1]
  rcases hSupport with ⟨hj, hM⟩ | ⟨hj, d, hd, f, hf, rfl⟩ | ⟨hj, d, hd, f, hf, hNe, rfl⟩
  · exact far_core_seed_shape_not_dvd_through_1294 hb hIdx hM hj hxLo hxHi hOrder hxEq
  · exact far_one_seed_shape_not_dvd_through_1294 hIdx hd hf hj hProd hxLo hxHi hOrder hxEq
  · exact far_two_seed_shape_not_dvd_through_1294 hIdx hd hf hNe hj hProd hxLo hxHi hOrder hxEq

/-- Outside the nine-prime catalog prefix, each seed prime requires its own
successor factor. The next prime outside that prefix is itself seed-free. -/
theorem core45_far_small_seed_places_of_catalog_checks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hsPrime : (padicValNat 2 n / 2).Prime) (hsLo : 2503 ≤ padicValNat 2 n / 2)
    (hsHi : padicValNat 2 n / 2 < 52109)
    (htPrime : (n.factorization 11 / 2).Prime) (htLo : 191 ≤ n.factorization 11 / 2)
    (htHi : n.factorization 11 / 2 < 59244)
    (hBinCheck : FarRankedSeedShapeCheck b 2 (padicValNat 2 n / 2))
    (hElevenCheck : FarRankedSeedShapeCheck b 11 (n.factorization 11 / 2)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let Kx := S.filter (fun p => p ∣ X)
    let Ky := S.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 →
      (9 + 2 * (Ky.card + Kx.card) ≤ S.card ∧ Ky.card + Kx.card ≤ 2) ∧
      ∃ A ⊆ S, A.card = 9 ∧ (∀ p ∈ A, p ∈ farNinePrimeList) ∧
        ∃ x ∈ S \ A, (∀ y ∈ S \ A, x ≤ y) ∧ (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
  intro P C T S G m e X Y Kx Ky hCount hG
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨A, hAS, hACard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
  change A ⊆ S at hAS
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hAT := hAS.trans hST
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (hP p (Finset.mem_sdiff.mp (hST hp)).1).1
  have hP11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 11)
  have hmEq : 2 * (m / 2) = m := by omega
  have heEq : 2 * (e / 2) = e := by omega
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hsOdd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have htOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have hBinOrder {p : ℕ} (hp : p.Prime) (hpLo : 122 < p) (hd : p ∣ X) :
      4 * (m / 2) ∣ p - 1 ∧ p ∣ (2 : ℕ) ^ (2 * (m / 2)) + 1 := by
    have hRaw := hd.trans (Nat.div_dvd_of_dvd h5)
    rw [← hmEq] at hRaw
    exact ⟨four_mul_index_dvd_prime_sub_one_of_binary_seed hp (by omega) hsPrime hsOdd hRaw, hRaw⟩
  have hElevenOrder {p : ℕ} (hp : p.Prime) (hpLo : 122 < p) (hd : p ∣ Y) :
      4 * (e / 2) ∣ p - 1 ∧ p ∣ 1 + (11 : ℕ) ^ (2 * (e / 2)) := by
    have hRaw := hd.trans (Nat.div_dvd_of_dvd h122)
    rw [← heEq] at hRaw
    exact ⟨four_mul_index_dvd_prime_sub_one_of_eleven_seed hp (by omega) htPrime htOdd hRaw, hRaw⟩
  have hANo (p : ℕ) (hp : p ∈ A) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
    have hpLo : 122 < p := (by decide : 122 < 58922351164924629223).trans_le (hFloor p (hAT hp))
    refine ⟨?_, ?_⟩
    · intro hd
      obtain ⟨hOrder, hRaw⟩ := hBinOrder (hPrime p (hAS hp)) hpLo hd
      exact far_nine_binary_not_dvd p (hCat p hp) (m / 2) hsPrime hsLo hsHi hOrder hRaw
    · intro hd
      obtain ⟨hOrder, hRaw⟩ := hElevenOrder (hPrime p (hAS hp)) hpLo hd
      rw [Nat.add_comm 1] at hRaw
      exact far_nine_prime_eleven_not_dvd p (hCat p hp) (e / 2) htPrime htLo htHi hOrder hRaw
  have hNo (x : ℕ) (hx : x ∈ S \ A)
      (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ A)
      (hSeed : x ∣ X ∨ x ∣ Y) : False := by
    obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
    have hxT := hST hxS
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    have hxOut : x ∈ P \ (C ∪ A) := Finset.mem_sdiff.mpr ⟨hxP,
      fun hxCA => (Finset.mem_union.mp hxCA).elim hxC hxA⟩
    have hxFloor := hFloor x hxT
    have hxLo : 122 < x := (by decide : 122 < 58922351164924629223).trans_le hxFloor
    have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
    have hxSucc := Nat.succ_le_of_lt hxHi
    have hCheck {j M : ℕ} (hEq : x + 1 = 2 * 11 ^ j * M)
        (hSupport : ShortElevenCatalogMultiplier b j M) : False := by
      rcases hSeed with hX | hY
      · obtain ⟨hOrder, hRaw⟩ := hBinOrder (hP x hxP).1 hxLo hX
        rw [Nat.add_comm] at hRaw
        exact hBinCheck hxFloor hxHi hOrder hEq hSupport hRaw
      · obtain ⟨hOrder, hRaw⟩ := hElevenOrder (hP x hxP).1 hxLo hY
        exact hElevenCheck hxFloor hxHi hOrder hEq hSupport hRaw
    have hFour : 4 ∣ x - 1 := by
      rcases hSeed with hX | hY
      · exact (dvd_mul_right 4 _).trans (hBinOrder (hP x hxP).1 hxLo hX).1
      · exact (dvd_mul_right 4 _).trans (hElevenOrder (hP x hxP).1 hxLo hY).1
    rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP hAT
        (fun p hp => hFloor p (hAT hp)) hxOut hFactors hxSucc hFour with hOnly | hOne | hPair
    · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
      exact hCheck hEq (Or.inl ⟨hj,
        far_small_binary_core_multiplier_mem hb hF hCard (mul_le_cut_of_successor hxSucc hEq)⟩)
    · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact hCheck hEq (Or.inr (Or.inl ⟨hj, d, hCat d hd, _, far_two_free_multiplier_mem hb hF hCard, rfl⟩))
    · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact hCheck hEq (Or.inr (Or.inr ⟨hj, d, hCat d hd, f, hCat f hf, hNe, rfl⟩))
  let R := S \ A
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P :=
    (Finset.mem_sdiff.mp (hST (Finset.mem_sdiff.mp hp).1)).1
  have hKR : K ⊆ R := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpA => hpSeed.elim (hANo p hpA).1 (hANo p hpA).2⟩
  have hK : K = R.filter (fun p => p ∣ X ∨ p ∣ Y) := by
    apply Finset.Subset.antisymm
    · intro p hp
      exact Finset.mem_filter.mpr ⟨hKR hp, (Finset.mem_filter.mp hp).2⟩
    · intro p hp
      obtain ⟨hpR, hpD⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpR).1, hpD⟩
  have hRFactor {r x : ℕ} (hx : x ∈ R) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11)
      (hrDvd : r ∣ x + 1) (hrOut : r ∉ C ∪ A) : r ∈ R := by
    have hxP := hRP x hx
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
    have hrHi := (Nat.le_of_dvd (Nat.succ_pos x) hrDvd).trans (Nat.succ_le_of_lt hxHi)
    have hrP := (facts hP (supported_eleven (e := e)) E).1
      r hr hrTwo (by simpa only [Finset.mem_singleton] using hr11) x hxP hrDvd
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hrP, fun hrC => hrOut (Finset.mem_union_left _ hrC)⟩, hrHi⟩,
      fun hrA => hrOut (Finset.mem_union_right _ hrA)⟩
  have hPack : 2 * K.card ≤ R.card := by
    rw [hK]
    apply seed_tail_count_le_complement hP E (fun p hp => hRP p hp) (fun hp => hP11 (hRP 11 hp)) h5 h122
    intro x hx
    obtain ⟨hxR, hxSeed⟩ := Finset.mem_filter.mp hx
    have hFactor : ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 ∧ r ∉ C ∪ A := by
      by_contra! hNone
      exact hNo x hxR hNone hxSeed
    obtain ⟨r, hr, hrTwo, hr11, hrDvd, hrOut⟩ := hFactor
    exact ⟨r, hRFactor hxR hr hrTwo hr11 hrDvd hrOut, hrDvd⟩
  change 2 * (S.filter fun p => p ∣ X ∨ p ∣ Y).card ≤ (S \ A).card at hPack
  have hDisjoint : Disjoint Kx Ky := Finset.disjoint_left.mpr fun p hpX hpY => by
    have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hd := Nat.dvd_gcd (Finset.mem_filter.mp hpX).2 (Finset.mem_filter.mp hpY).2
    rw [hCoprime.gcd_eq_one] at hd
    exact (hPrime p (Finset.mem_filter.mp hpX).1).ne_one (Nat.dvd_one.mp hd)
  have hUnion : S.filter (fun p => p ∣ X ∨ p ∣ Y) = Kx ∪ Ky := by
    ext p
    simp only [Kx, Ky, Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hUnion, Finset.card_union_of_disjoint hDisjoint,
    Finset.card_sdiff_of_subset hAS, hACard] at hPack
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hALe := Finset.card_le_card hAS
  refine ⟨⟨by omega, by omega⟩, A, hAS, hACard, hCat, ?_⟩
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  have hR : (S \ A).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hAS, hACard]
    omega
  let x := (S \ A).min' hR
  have hx : x ∈ S \ A := Finset.min'_mem _ _
  have hxMin (p : ℕ) (hp : p ∈ S \ A) : x ≤ p := Finset.min'_le _ _ hp
  have hxP := (Finset.mem_sdiff.mp (hST (Finset.mem_sdiff.mp hx).1)).1
  have hxTwo : 2 ∣ x + 1 := by
    have hOdd := Nat.odd_iff.mp ((hP x hxP).1.odd_of_ne_two (hP x hxP).2)
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hxFactors (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11)
      (hrDvd : r ∣ x + 1) : r ∈ C ∪ A := by
    by_contra hrOut
    have hrR := hRFactor hx hr hrTwo hr11 hrDvd hrOut
    have hCoprime : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hrTwo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd).symm)
    have hDouble := hCoprime.mul_dvd_of_dvd_of_dvd hxTwo hrDvd
    have hDoubleLe := Nat.le_of_dvd (Nat.succ_pos x) hDouble
    have hrSize := hr.two_le
    have hrLess : r < x := by omega
    exact hrLess.not_ge (hxMin r hrR)
  exact ⟨x, hx, hxMin, fun hd => hNo x hx hxFactors (Or.inl hd), fun hd => hNo x hx hxFactors (Or.inr hd)⟩

/-- Outside the nine-prime catalog prefix, each seed prime requires its own
successor factor. The next prime outside that prefix is itself seed-free. -/
theorem core45_far_small_seed_places_and_tenth_below_1138 {n b : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let Kx := S.filter (fun p => p ∣ X)
    let Ky := S.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 → (m / 2 = 2657 ∨ m / 2 = 2659) →
      (e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) →
      (9 + 2 * (Ky.card + Kx.card) ≤ S.card ∧ Ky.card + Kx.card ≤ 2) ∧
      ∃ A ⊆ S, A.card = 9 ∧ (∀ p ∈ A, p ∈ farNinePrimeList) ∧
        ∃ x ∈ S \ A, (∀ y ∈ S \ A, x ≤ y) ∧ (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
  intro P C T S G m e X Y Kx Ky hCount hG hs heCases
  have hsData : (m / 2).Prime ∧ (2, m / 2) ∈ farSeedIndicesThrough1294 := by
    rcases hs with hs | hs <;> rw [hs] <;> exact ⟨by norm_num, by decide⟩
  have htCases : e / 2 = 419 ∨ e / 2 = 421 ∨ e / 2 = 449 ∨ e / 2 = 457 := by omega
  have htData : (e / 2).Prime ∧ e / 2 ∈ shortCatalogElevenHalves := by
    rcases htCases with ht | ht | ht | ht <;> rw [ht] <;> exact ⟨by norm_num, by decide⟩
  exact core45_far_small_seed_places_of_catalog_checks h hS hm4 he4 hb hCore hAbsent
    hsData.1 (show 2503 ≤ m / 2 by omega) (show m / 2 < 52109 by omega)
    htData.1 (show 191 ≤ e / 2 by omega) (show e / 2 < 59244 by omega)
    (far_seed_shape_check_through_1294 hb hsData.2)
    (far_short_eleven_catalog_shape_not_dvd hb htData.2) hCount hG

/-- At most two small exterior primes divide the two normalized seeds. -/
theorem core45_far_small_seed_places_below_1138 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let Kx := S.filter (fun p => p ∣ X)
    let Ky := S.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 → (m / 2 = 2657 ∨ m / 2 = 2659) →
      (e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) →
      9 + 2 * (Ky.card + Kx.card) ≤ S.card ∧ Ky.card + Kx.card ≤ 2 := by
  intro P T S G m e X Y Kx Ky hCount hG hs heCases
  exact (core45_far_small_seed_places_and_tenth_below_1138 h hS hm4 he4 hb hCore hAbsent
    hCount hG hs heCases).1

#print axioms far_seed_shape_check_through_1294
#print axioms core45_far_small_seed_places_of_catalog_checks
#print axioms core45_far_small_seed_places_below_1138
#print axioms core45_far_small_seed_places_and_tenth_below_1138

end OMA.Erdos1052Z11FarSmallSeedPlacesBelow1138
