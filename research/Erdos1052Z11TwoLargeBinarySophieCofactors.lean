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
  change (∏ p ∈ S, p) ≤ M → B.card = 2 →
      ∃ u v du dv : ℕ, B = {u, v} ∧ u ≠ v ∧
        0 < du ∧ du ≤ 5 * M ∧ 0 < dv ∧ dv ≤ 5 * M ∧
        sophieMinus s = u * du ∧ sophiePlus s = v * dv ∧
        2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (u * v)
  intro hSmall hB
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
  have hSubProduct {U : Finset ℕ} (hUS : U ⊆ S) : (∏ p ∈ U, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le hUS (fun p _ => Nat.zero_le p)
      (fun p hp _ => (hPrime p (Finset.mem_of_mem_filter _ hp)).pos)).trans hSmall
  have hSelect {a : ℕ} (haDvd : a ∣ X) (haLarge : M < a) :
      ∃ p ∈ B, p ∈ T.filter (fun p => p ∣ a) := by
    let U := T.filter (fun p => p ∣ a)
    have hUProd : (∏ p ∈ U, p) = a := prime_divisor_filter_product_eq hPrime (haDvd.trans hXDvd)
    have hLarge : ∃ p ∈ U, 10 ^ 45 < p := by
      by_contra! hAll
      have hUS : U ⊆ S := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hp, hAll p hp⟩
      exact haLarge.not_ge (hUProd ▸ hSubProduct hUS)
    obtain ⟨p, hp, hpLarge⟩ := hLarge
    obtain ⟨hpT, hpA⟩ := Finset.mem_filter.mp hp
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpA.trans haDvd⟩, hp⟩
  obtain ⟨u, huB, huMinus⟩ := hSelect hMinusX (hBlockLarge hMinusLo)
  obtain ⟨v, hvB, hvPlus⟩ := hSelect hPlusX (hBlockLarge hPlusLo)
  let Minus := T.filter (fun p => p ∣ aMinus)
  let Plus := T.filter (fun p => p ∣ aPlus)
  have hDisjoint : Disjoint Minus Plus := Finset.disjoint_left.mpr fun p hpMinus hpPlus =>
    let ⟨hpT, hpA⟩ := Finset.mem_filter.mp hpMinus
    let hpC := (Finset.mem_filter.mp hpPlus).2
    (hPrime p hpT).coprime_iff_not_dvd.mp (hBlocksCoprime.coprime_dvd_right hpC).symm hpA
  have huv : u ≠ v := fun hEq => Finset.disjoint_left.mp hDisjoint huMinus (hEq.symm ▸ hvPlus)
  have hPair : ({u, v} : Finset ℕ) ⊆ B :=
    Finset.insert_subset huB (Finset.singleton_subset_iff.mpr hvB)
  have hBShape : B = {u, v} := (Finset.eq_of_subset_of_card_le hPair
    (hB.trans (Finset.card_pair_eq_two_iff.mpr huv).symm).le).symm
  have hCofactor {a c p q : ℕ} (haDvd : a ∣ X) (hcPos : 0 < c) (hcHi : c ≤ 5)
      (hp : p ∈ T.filter (fun x => x ∣ a)) (hqOut : q ∉ T.filter (fun x => x ∣ a))
      (hPairShape : B = {p, q}) :
      ∃ d : ℕ, 0 < d ∧ d ≤ 5 * M ∧ c * a = p * d := by
    let U := T.filter (fun x => x ∣ a)
    let d := c * (∏ x ∈ U.erase p, x)
    have hUProd : (∏ x ∈ U, x) = a := prime_divisor_filter_product_eq hPrime (haDvd.trans hXDvd)
    have hEraseSubT : U.erase p ⊆ T := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    have hEraseS : U.erase p ⊆ S := by
      intro x hx
      have hxT := hEraseSubT hx
      have hxA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      refine Finset.mem_filter.mpr ⟨hxT, le_of_not_gt ?_⟩
      intro hxLarge
      have hxB : x ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxLarge⟩, hxA.trans haDvd⟩
      rw [hPairShape] at hxB
      rcases Finset.mem_insert.mp hxB with hxP | hxQ
      · exact (Finset.ne_of_mem_erase hx) hxP
      · exact hqOut (Finset.mem_singleton.mp hxQ ▸ Finset.mem_of_mem_erase hx)
    have hdPos : 0 < d := Nat.mul_pos hcPos (Finset.prod_pos fun x hx => (hPrime x (hEraseSubT hx)).pos)
    have hdHi : d ≤ 5 * M := Nat.mul_le_mul hcHi (hSubProduct hEraseS)
    refine ⟨d, hdPos, hdHi, ?_⟩
    change c * a = p * (c * ∏ x ∈ U.erase p, x)
    rw [← hUProd, ← Finset.mul_prod_erase U (fun x => x) hp]
    ac_rfl
  have hvOutMinus : v ∉ Minus := fun hp => Finset.disjoint_left.mp hDisjoint hp hvPlus
  have huOutPlus : u ∉ Plus := fun hp => Finset.disjoint_left.mp hDisjoint huMinus hp
  obtain ⟨du, hduPos, hduHi, hdu⟩ := hCofactor hMinusX hcMinusPos hcMinusHi huMinus hvOutMinus hBShape
  have hBFlip : B = {v, u} := hBShape.trans (Finset.pair_comm u v)
  obtain ⟨dv, hdvPos, hdvHi, hdv⟩ := hCofactor hPlusX hcPlusPos hcPlusHi hvPlus huOutPlus hBFlip
  have hQProd : (∏ p ∈ Q, p) = X := prime_divisor_filter_product_eq hPrime hXDvd
  have hQB : Q \ S = B := by
    ext p
    simp only [Q, S, G, B, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hpT, hpX⟩, hpOut⟩
      exact ⟨⟨hpT, lt_of_not_ge (fun hpSmall => hpOut ⟨hpT, hpSmall⟩)⟩, hpX⟩
    · rintro ⟨⟨hpT, hpLarge⟩, hpX⟩
      exact ⟨⟨hpT, hpX⟩, fun hpS => hpLarge.not_ge hpS.2⟩
  have hBProd : (∏ p ∈ B, p) = u * v := by rw [hBShape, Finset.prod_pair huv]
  have hFactor : (∏ p ∈ S ∩ Q, p) * (u * v) = X := by
    rw [← hBProd, ← hQB, Finset.inter_comm S Q, Finset.prod_inter_mul_prod_sdiff, hQProd]
  refine ⟨u, v, du, dv, hBShape, huv, hduPos, hduHi, hdvPos, hdvHi,
    hMinus.trans hdu, hPlus.trans hdv, ?_⟩
  rw [Nat.mul_assoc, hFactor]
  exact (Nat.mul_div_cancel' (five_dvd_binary_seed hm4)).symm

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

#print axioms core45_two_large_binary_sophie_cofactors_of_product
#print axioms core45_two_large_binary_sophie_cofactors

end OMA.Erdos1052Z11TwoLargeBinarySophieCofactors
