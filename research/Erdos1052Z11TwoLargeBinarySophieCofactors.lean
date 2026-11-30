import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11NestedSophieDivisibility
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11TwoLargeBinarySophieCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 3200

private theorem core45_sophie_large_blocks {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : M ≤ 10 ^ 442) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    (∏ p ∈ S, p) ≤ M →
      ∃ BMinus BPlus : Finset ℕ,
        B = BMinus ∪ BPlus ∧ Disjoint BMinus BPlus ∧
        BMinus.Nonempty ∧ BPlus.Nonempty ∧ (∏ p ∈ S ∩ Q, p) ≤ M ∧
        (∀ u, BMinus = {u} →
          ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧ sophieMinus s = u * d) ∧
        (∀ v, BPlus = {v} →
          ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧ sophiePlus s = v * d) ∧
        2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (∏ p ∈ B, p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let Q := T.filter (fun p => p ∣ X)
  let B := G.filter (fun p => p ∣ X)
  change (∏ p ∈ S, p) ≤ M → _
  intro hSmall
  change m % 4 = 2 at hm4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  obtain ⟨aMinus, aPlus, hBlocks, hMinusLo, hPlusLo, _, _,
      ⟨cMinus, hcMinusHi, hcMinusPos, hMinus⟩, ⟨cPlus, hcPlusHi, hcPlusPos, hPlus⟩⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  change sophieMinus s = cMinus * aMinus at hMinus
  change sophiePlus s = cPlus * aPlus at hPlus
  have hXBlocks : X = aMinus * aPlus := by simpa only [X, hmEq] using hBlocks
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hXDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hMinusX : aMinus ∣ X := hXBlocks.symm ▸ dvd_mul_right aMinus aPlus
  have hPlusX : aPlus ∣ X := hXBlocks.symm ▸ dvd_mul_left aPlus aMinus
  have hBlocksCoprime : aMinus.Coprime aPlus :=
    coprime_of_mul_dvd_prime_product hPrime (hXBlocks ▸ hXDvd)
  have hBlockLarge {a : ℕ} (ha : (2 : ℕ) ^ (s - 1) ≤ 5 * a) : M < a :=
    Nat.lt_of_mul_lt_mul_left (calc
      5 * M ≤ 5 * 10 ^ 442 := Nat.mul_le_mul_left 5 hM
      _ < (2 : ℕ) ^ 2502 := by decide +kernel
      _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      _ ≤ _ := ha)
  have hProdMono {U V : Finset ℕ} (hUV : U ⊆ V) (hVT : V ⊆ T) :
      (∏ p ∈ U, p) ≤ (∏ p ∈ V, p) :=
    Finset.prod_le_prod_of_subset_of_one_le hUV (fun p _ => Nat.zero_le p)
      (fun p hp _ => (hPrime p (hVT hp)).pos)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSmallQ : (∏ p ∈ S ∩ Q, p) ≤ M :=
    (hProdMono Finset.inter_subset_left hST).trans hSmall
  have hBlockNonempty {a : ℕ} (haDvd : a ∣ X) (haLarge : M < a) :
      (G.filter (fun p => p ∣ a)).Nonempty := by
    let U := T.filter (fun p => p ∣ a)
    have hUProd : (∏ p ∈ U, p) = a := prime_divisor_filter_product_eq hPrime (haDvd.trans hXDvd)
    have hLarge : ∃ p ∈ U, 10 ^ 45 < p := by
      by_contra! hAll
      have hUS : U ⊆ S := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hp, hAll p hp⟩
      exact haLarge.not_ge (hUProd ▸ (hProdMono hUS hST).trans hSmall)
    obtain ⟨p, hp, hpLarge⟩ := hLarge
    obtain ⟨hpT, hpA⟩ := Finset.mem_filter.mp hp
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpA⟩⟩
  let BMinus := G.filter (fun p => p ∣ aMinus)
  let BPlus := G.filter (fun p => p ∣ aPlus)
  have hUnion : B = BMinus ∪ BPlus := by
    ext p
    simp only [B, BMinus, BPlus, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpG, hpX⟩
      have hpPrime := hPrime p (Finset.mem_of_mem_filter _ hpG)
      rw [hXBlocks] at hpX
      rcases hpPrime.dvd_mul.mp hpX with hpA | hpC
      · exact Or.inl ⟨hpG, hpA⟩
      · exact Or.inr ⟨hpG, hpC⟩
    · rintro (⟨hpG, hpA⟩ | ⟨hpG, hpC⟩)
      · exact ⟨hpG, hpA.trans hMinusX⟩
      · exact ⟨hpG, hpC.trans hPlusX⟩
  have hDisjoint : Disjoint BMinus BPlus := Finset.disjoint_left.mpr fun p hpMinus hpPlus =>
    let ⟨hpG, hpA⟩ := Finset.mem_filter.mp hpMinus
    let hpC := (Finset.mem_filter.mp hpPlus).2
    (hPrime p (Finset.mem_of_mem_filter _ hpG)).coprime_iff_not_dvd.mp
      (hBlocksCoprime.coprime_dvd_right hpC).symm hpA
  have hCofactor {a c p : ℕ} (haDvd : a ∣ X) (hcPos : 0 < c) (hcHi : c ≤ 5)
      (hLargeBlock : G.filter (fun x => x ∣ a) = {p}) :
      ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ x ∈ S ∩ Q, x) ∧ c * a = p * d := by
    let U := T.filter (fun x => x ∣ a)
    let d := c * (∏ x ∈ U.erase p, x)
    have hUProd : (∏ x ∈ U, x) = a := prime_divisor_filter_product_eq hPrime (haDvd.trans hXDvd)
    have hpLarge : p ∈ G.filter (fun x => x ∣ a) := by simp [hLargeBlock]
    obtain ⟨hpG, hpA⟩ := Finset.mem_filter.mp hpLarge
    have hp : p ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpG, hpA⟩
    have hEraseSubT : U.erase p ⊆ T := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    have hEraseS : U.erase p ⊆ S ∩ Q := by
      intro x hx
      have hxT := hEraseSubT hx
      have hxA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      have hxSmall : x ≤ 10 ^ 45 := by
        by_contra! hxLarge
        have hxB : x ∈ G.filter (fun x => x ∣ a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxLarge⟩, hxA⟩
        rw [hLargeBlock] at hxB
        exact (Finset.ne_of_mem_erase hx) (Finset.mem_singleton.mp hxB)
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxSmall⟩,
        Finset.mem_filter.mpr ⟨hxT, hxA.trans haDvd⟩⟩
    have hdPos : 0 < d := Nat.mul_pos hcPos (Finset.prod_pos fun x hx => (hPrime x (hEraseSubT hx)).pos)
    have hdHi : d ≤ 5 * (∏ x ∈ S ∩ Q, x) := Nat.mul_le_mul hcHi
      (hProdMono hEraseS (Finset.inter_subset_left.trans hST))
    refine ⟨d, hdPos, hdHi, ?_⟩
    change c * a = p * (c * ∏ x ∈ U.erase p, x)
    rw [← hUProd, ← Finset.mul_prod_erase U (fun x => x) hp]
    ac_rfl
  have hQProd : (∏ p ∈ Q, p) = X := prime_divisor_filter_product_eq hPrime hXDvd
  have hQB : Q \ S = B := by
    ext p
    simp only [Q, S, G, B, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hpT, hpX⟩, hpOut⟩
      exact ⟨⟨hpT, lt_of_not_ge (fun hpSmall => hpOut ⟨hpT, hpSmall⟩)⟩, hpX⟩
    · rintro ⟨⟨hpT, hpLarge⟩, hpX⟩
      exact ⟨⟨hpT, hpX⟩, fun hpS => hpLarge.not_ge hpS.2⟩
  have hFactor : (∏ p ∈ S ∩ Q, p) * (∏ p ∈ B, p) = X := by
    rw [← hQB, Finset.inter_comm S Q, Finset.prod_inter_mul_prod_sdiff, hQProd]
  have hRaw : 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (∏ p ∈ B, p) := by
    rw [Nat.mul_assoc, hFactor]
    exact (Nat.mul_div_cancel' (five_dvd_binary_seed hm4)).symm
  refine ⟨BMinus, BPlus, hUnion, hDisjoint, hBlockNonempty hMinusX (hBlockLarge hMinusLo),
    hBlockNonempty hPlusX (hBlockLarge hPlusLo), hSmallQ, ?_, ?_, hRaw⟩
  · intro u hu
    obtain ⟨d, hdPos, hdHi, hEq⟩ := hCofactor hMinusX hcMinusPos hcMinusHi hu
    exact ⟨d, hdPos, hdHi, hMinus.trans hEq⟩
  · intro v hv
    obtain ⟨d, hdPos, hdHi, hEq⟩ := hCofactor hPlusX hcPlusPos hcPlusHi hv
    exact ⟨d, hdPos, hdHi, hPlus.trans hEq⟩

/-- With two large binary seed factors, each Sophie Germain block contains
one of them. Its cofactor is bounded by five times the small exterior product bound. -/
theorem core45_two_large_binary_sophie_cofactors_of_product {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : M ≤ 10 ^ 442) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    (∏ p ∈ S, p) ≤ M → B.card = 2 →
      ∃ u v du dv : ℕ, B = {u, v} ∧ u ≠ v ∧
        0 < du ∧ du ≤ 5 * M ∧ 0 < dv ∧ dv ≤ 5 * M ∧
        sophieMinus s = u * du ∧ sophiePlus s = v * dv ∧
        2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (u * v) := by
  dsimp only
  intro hSmall hB
  obtain ⟨minus, plus, hUnion, hDisjoint, hMinusNonempty, hPlusNonempty, hSmallQ, hMinus, hPlus, hRaw⟩ :=
    core45_sophie_large_blocks h hS hm4 he4 hb hCore hM hSmall
  have hSize : minus.card + plus.card = 2 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hUnion]
    exact hB
  have hMinusPos := Finset.card_pos.mpr hMinusNonempty
  have hPlusPos := Finset.card_pos.mpr hPlusNonempty
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show minus.card = 1 by omega)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show plus.card = 1 by omega)
  have huv : u ≠ v := by
    intro heq
    subst v
    rw [hu, hv] at hDisjoint
    exact Finset.disjoint_left.mp hDisjoint (Finset.mem_singleton_self u) (Finset.mem_singleton_self u)
  have hBPair := hUnion.trans (show minus ∪ plus = {u, v} by rw [hu, hv, Finset.singleton_union])
  obtain ⟨du, hduPos, hduHi, hduEq⟩ := hMinus u hu
  obtain ⟨dv, hdvPos, hdvHi, hdvEq⟩ := hPlus v hv
  have hScale := Nat.mul_le_mul_left 5 hSmallQ
  refine ⟨u, v, du, dv, hBPair, huv, hduPos, hduHi.trans hScale,
    hdvPos, hdvHi.trans hScale, hduEq, hdvEq, ?_⟩
  simpa only [hBPair, Finset.prod_pair huv] using hRaw

/-- Specialize the cofactor bound to the common small exterior product cutoff. -/
theorem core45_two_large_binary_sophie_cofactors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    (∏ p ∈ S, p) ≤ 10 ^ 442 → B.card = 2 →
      ∃ u v du dv : ℕ, B = {u, v} ∧ u ≠ v ∧
        0 < du ∧ du ≤ 5 * 10 ^ 442 ∧ 0 < dv ∧ dv ≤ 5 * 10 ^ 442 ∧
        sophieMinus s = u * du ∧ sophiePlus s = v * dv ∧
        2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (u * v) :=
  core45_two_large_binary_sophie_cofactors_of_product h hS hm4 he4 hb hCore (M := 10 ^ 442) le_rfl

/-- Each large binary prime is alone in its sign block when there are two.
With three large binary primes, one sign block still has a single large prime. -/
theorem core45_single_sophie_cofactors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    (∏ p ∈ S, p) ≤ 10 ^ 442 →
      (B.card = 2 → ∀ u ∈ B, ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧
        (sophieMinus s = u * d ∨ sophiePlus s = u * d)) ∧
      (B.card = 3 → ∃ u ∈ B, ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧
        (sophieMinus s = u * d ∨ sophiePlus s = u * d)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  let B := G.filter (fun p => p ∣ X)
  let HasCofactor (u : ℕ) : Prop :=
    ∃ d : ℕ, 0 < d ∧ d ≤ 5 * (∏ p ∈ S ∩ Q, p) ∧
      (sophieMinus s = u * d ∨ sophiePlus s = u * d)
  change (∏ p ∈ S, p) ≤ 10 ^ 442 →
    (B.card = 2 → ∀ u ∈ B, HasCofactor u) ∧ (B.card = 3 → ∃ u ∈ B, HasCofactor u)
  intro hSmall
  obtain ⟨minus, plus, hUnion, hDisjoint, hMinusNonempty, hPlusNonempty, _, hMinus, hPlus, _⟩ :=
    core45_sophie_large_blocks h hS hm4 he4 hb hCore le_rfl hSmall
  change B = minus ∪ plus at hUnion
  have hSize : B.card = minus.card + plus.card := by
    rw [hUnion, Finset.card_union_of_disjoint hDisjoint]
  have hMinusPos := Finset.card_pos.mpr hMinusNonempty
  have hPlusPos := Finset.card_pos.mpr hPlusNonempty
  have hSingleton {F : Finset ℕ} {u : ℕ} (hu : u ∈ F) (hCard : F.card = 1) : F = {u} := by
    have hCardLe : F.card ≤ ({u} : Finset ℕ).card := by
      simpa only [Finset.card_singleton] using hCard.le
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu) hCardLe).symm
  have hFromMinus {u : ℕ} (hu : u ∈ minus) (hCard : minus.card = 1) : HasCofactor u := by
    obtain ⟨d, hdPos, hdHi, hd⟩ := hMinus u (hSingleton hu hCard)
    exact ⟨d, hdPos, hdHi, Or.inl hd⟩
  have hFromPlus {u : ℕ} (hu : u ∈ plus) (hCard : plus.card = 1) : HasCofactor u := by
    obtain ⟨d, hdPos, hdHi, hd⟩ := hPlus u (hSingleton hu hCard)
    exact ⟨d, hdPos, hdHi, Or.inr hd⟩
  constructor
  · intro hCard u hu
    rw [hUnion] at hu
    rcases Finset.mem_union.mp hu with huMinus | huPlus
    · exact hFromMinus huMinus (by omega)
    · exact hFromPlus huPlus (by omega)
  · intro hCard
    have hOne : minus.card = 1 ∨ plus.card = 1 := by omega
    rcases hOne with hOneMinus | hOnePlus
    · obtain ⟨u, hu⟩ := hMinusNonempty
      exact ⟨u, hUnion.symm ▸ Finset.mem_union_left _ hu, hFromMinus hu hOneMinus⟩
    · obtain ⟨u, hu⟩ := hPlusNonempty
      exact ⟨u, hUnion.symm ▸ Finset.mem_union_right _ hu, hFromPlus hu hOnePlus⟩

#print axioms core45_single_sophie_cofactors
#print axioms core45_two_large_binary_sophie_cofactors_of_product
#print axioms core45_two_large_binary_sophie_cofactors

end OMA.Erdos1052Z11TwoLargeBinarySophieCofactors
