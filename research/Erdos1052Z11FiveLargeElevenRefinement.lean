import Erdos1052Z11FiveLargeElevenValuationBound
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11TwoElevenDivisorsTailGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeElevenRefinement

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport
  (prime_divisor_filter_product_eq core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_eleven_supplier_of_five_large)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11NearSmallExteriorProduct (core45_near_small_exterior_product_le_of_five_large)
open OMA.Erdos1052Z11FiveLargeBinaryValuationBound
  (core45_m_lt_19502_of_five_large core45_near_m_lt_16126_of_five_large)
open OMA.Erdos1052Z11TwoElevenDivisorsTailGap (no_balance_with_two_eleven_divisors)
open private W weight_one from Erdos1052Z11Without240283
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private binary_folded_prefix_data_for_tail from Erdos1052Z11FiveLargeElevenValuationBound
open private small_product_of_five_large from Erdos1052Z11FiveLargeBinaryValuationBound

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 60000

/-- At least one prime in the folded tail comes from neither seed. The
large prime divisors of the normalized eleven seed occupy the other places. -/
theorem core45_binary_folded_eleven_support_data_for_tail {n b M k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let E := (11 : ℕ) ^ n.factorization 11
    let A := (2 : ℕ) ^ padicValNat 2 n
    let G := T.filter (fun p => 10 ^ 45 < p)
    let V := G.filter (fun p => p ∣ (1 + E) / 122)
    T.card ≤ 18 → G.card ≤ k + 2 →
    (∃ r ∈ G, (¬ r ∣ A + 1) ∧ (¬ r ∣ 1 + E)) →
    (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ M →
      ∃ D : Finset ℕ,
        (∀ p ∈ P, 0 < p) ∧ D ⊆ P ∧ (P \ D).card ≤ k ∧
        V ⊆ P \ D ∧ V.card ≤ k - 1 ∧ E ≤ 122 * M * ∏ p ∈ V, p ∧
        (W A * ∏ p ∈ D, W p).den ≤ A * (10 ^ 194 * M) ∧
        W E * W A * ∏ p ∈ P, W p = 2 := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let e := n.factorization 11
  let E := (11 : ℕ) ^ e
  let A := (2 : ℕ) ^ padicValNat 2 n
  let X := (A + 1) / 5
  let Z := (1 + E) / 122
  let Q := T.filter (fun p => p ∣ X)
  let D := (C ∪ (S \ Q)) ∪ Q
  let F := T.filter (fun p => p ∣ Z)
  let U := F ∩ S
  let V := G.filter (fun p => p ∣ Z)
  change T.card ≤ 18 → G.card ≤ k + 2 →
    (∃ r ∈ G, (¬ r ∣ A + 1) ∧ (¬ r ∣ 1 + E)) → (∏ p ∈ S, p) ≤ M → _
  intro hCount hG hNonseed hM
  have hQT : Q ⊆ T := Finset.filter_subset _ _
  obtain ⟨hXProd, hXCard⟩ := core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨hpPos, hDP, hTail, hDen, hBalance⟩ :=
    binary_folded_prefix_data_for_tail (k := k) h hS hm4 hb hCore hQT hXProd hXCard hG hM
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hTP hp)))
  obtain ⟨hJoint, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Z ∣ ∏ p ∈ T, p at hJoint
  change X.Coprime Z at hCoprime
  have hFProd : (∏ p ∈ F, p) = Z :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_left Z X).trans hJoint)
  have h122 : 122 ∣ 1 + E := calc
    (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
      Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
    _ = 1 + E := (half_seed_spec (by change e % 4 = 2 at he4; omega : e % 2 = 0)).1
  have hInTail (p : ℕ) (hp : p ∈ T) (hpS : p ∉ S) (hpX : ¬ p ∣ X) : p ∈ P \ D := by
    have hpC := (Finset.mem_sdiff.mp hp).2
    have hpQ : p ∉ Q := fun hpQ => hpX (Finset.mem_filter.mp hpQ).2
    refine Finset.mem_sdiff.mpr ⟨hTP hp, ?_⟩
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or]
    exact ⟨⟨hpC, fun hU => hpS hU.1⟩, hpQ⟩
  have hV (p : ℕ) (hpV : p ∈ V) : p ∈ P \ D := by
    obtain ⟨hpG, hpZ⟩ := Finset.mem_filter.mp hpV
    obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hpG
    have hpS : p ∉ S := fun hpS => hpBig.not_ge (Finset.mem_filter.mp hpS).2
    exact hInTail p hpT hpS ((hPrime p hpT).coprime_iff_not_dvd.mp
      (hCoprime.coprime_dvd_right hpZ).symm)
  obtain ⟨r, hrG, hrBinary, hrEleven⟩ := hNonseed
  have hrParts : r ∈ T ∧ 10 ^ 45 < r := Finset.mem_filter.mp hrG
  have hr := hInTail r hrParts.1
    (fun hrS => hrParts.2.not_ge (Finset.mem_filter.mp hrS).2)
    (fun hrX => hrBinary (hrX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))))
  have hrV : r ∉ V := fun hrV =>
    hrEleven ((Finset.mem_filter.mp hrV).2.trans (Nat.div_dvd_of_dvd h122))
  have hVCard : V.card ≤ k - 1 := by
    have hSub : insert r V ⊆ P \ D := Finset.insert_subset hr hV
    have hCard := (Finset.card_le_card hSub).trans hTail
    rw [Finset.card_insert_of_notMem hrV] at hCard
    exact Nat.le_sub_of_add_le hCard
  have hUS : U ⊆ S := Finset.inter_subset_right
  have hUProd : (∏ p ∈ U, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le hUS (fun p _ => Nat.zero_le p)
      (fun p hp _ => hpPos p (hTP (Finset.mem_of_mem_filter _ hp)))).trans hM
  have hFsplit : (∏ p ∈ V, p) * ∏ p ∈ U, p = ∏ p ∈ F, p := by
    have hDiff : V = F \ U := by
      ext p
      simp only [V, G, F, U, S, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hpT, hpBig⟩, hpZ⟩
        exact ⟨⟨hpT, hpZ⟩, fun hpU => hpBig.not_ge hpU.2.2⟩
      · rintro ⟨⟨hpT, hpZ⟩, hpOut⟩
        exact ⟨⟨hpT, lt_of_not_ge (fun hpSmall => hpOut ⟨⟨hpT, hpZ⟩, hpT, hpSmall⟩)⟩, hpZ⟩
    rw [hDiff, Finset.prod_sdiff (show U ⊆ F from Finset.inter_subset_left)]
  have hSupport : E ≤ 122 * M * ∏ p ∈ V, p := calc
    _ ≤ 1 + E := Nat.le_add_left _ _
    _ = 122 * ∏ p ∈ F, p := by rw [hFProd, Nat.mul_div_cancel' h122]
    _ = (122 * ∏ p ∈ U, p) * ∏ p ∈ V, p := by rw [← hFsplit]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 122 hUProd)
  exact ⟨D, hpPos, hDP, hTail, hV, hVCard, hSupport, hDen, hBalance⟩

/-- The folded binary prefix leaves at most three primes, including a prime
from neither seed. The large exterior divisors of the normalized eleven seed
form a subset of this tail and contribute at most two factors. -/
theorem core45_binary_folded_eleven_support_data {n b M : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let E := (11 : ℕ) ^ n.factorization 11
    let A := (2 : ℕ) ^ padicValNat 2 n
    let G := T.filter (fun p => 10 ^ 45 < p)
    let V := G.filter (fun p => p ∣ (1 + E) / 122)
    T.card ≤ 18 → G.card ≤ 5 →
    (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ M →
      ∃ D : Finset ℕ,
        (∀ p ∈ P, 0 < p) ∧ D ⊆ P ∧ (P \ D).card ≤ 3 ∧
        V ⊆ P \ D ∧ V.card ≤ 2 ∧ E ≤ 122 * M * ∏ p ∈ V, p ∧
        (W A * ∏ p ∈ D, W p).den ≤ A * (10 ^ 194 * M) ∧
        W E * W A * ∏ p ∈ P, W p = 2 := by
  dsimp only
  intro hCount hG hM
  obtain ⟨r, hrG, _, _, hrBinary, hrEleven, _⟩ :=
    core45_eleven_supplier_of_five_large h hS hm4 he4 hb hCore heLarge hCount hG
  exact core45_binary_folded_eleven_support_data_for_tail (k := 3) h hS hm4 he4 hb hCore
    hCount hG ⟨r, hrG, hrBinary, hrEleven⟩ hM

/-- The two possible large eleven divisors bound the seed in terms of the
folded denominator and the product of the small exteriors. -/
theorem core45_eleven_power_lt_of_five_large {n b M a : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) (hM : 0 < M) (ha : 2 ≤ a)
    (hDenBound : 2 ^ padicValNat 2 n * (10 ^ 194 * M) ≤ 10 ^ (a - 2)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ M →
      (11 : ℕ) ^ n.factorization 11 < 122 * M * 10 ^ (6 * a) := by
  dsimp only
  intro hCount hG hSmall
  by_contra! hSeed
  obtain ⟨D, hP, hDP, hTail, hV, hVCard, hSupport, hDen, hBal⟩ :=
    core45_binary_folded_eleven_support_data h hS hm4 he4 hb hCore heLarge hCount hG hSmall
  exact no_balance_with_two_eleven_divisors (a := a)
    (zero_lt_one.trans_le (weight_one (2 ^ padicValNat 2 n))) hP hDP hTail hV hVCard
    (Nat.mul_pos (by decide) hM) hSupport ha (hDen.trans hDenBound) hSeed hBal

/-- Only two of the three remaining prime divisors can contribute to the
eleven seed, which improves the upper bound for its exponent. -/
theorem core45_eleven_lt_38890_of_five_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → n.factorization 11 < 38890 := by
  dsimp only
  intro hCount hG
  by_contra! he
  have hm := core45_m_lt_19502_of_five_large h hS hm4 he4 hb hCore heLarge hCount hG
  have hLarge := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hDenBound : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 585) ≤ 10 ^ (6652 - 2) := calc
    _ ≤ 2 ^ 19501 * (10 ^ 194 * 10 ^ 585) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by decide +kernel
  have hSeed : 122 * 10 ^ 585 * 10 ^ (6 * 6652) ≤ 11 ^ n.factorization 11 :=
    (by decide +kernel : 122 * 10 ^ 585 * 10 ^ (6 * 6652) ≤ (11 : ℕ) ^ 38890).trans
      (Nat.pow_le_pow_right (by decide) he)
  have hPower := core45_eleven_power_lt_of_five_large (a := 6652) h hS hm4 he4 hb hCore
    heLarge (by decide) (by decide) hDenBound hCount hG (small_product_of_five_large hCount hLarge)
  exact hPower.not_ge hSeed

/-- With a close prime, the smaller folded prefix gives a lower ceiling. -/
theorem core45_near_eleven_lt_32182_of_five_large {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → n.factorization 11 < 32182 := by
  dsimp only
  intro hCount hG
  by_contra! he
  have hm := core45_near_m_lt_16126_of_five_large h hS hm4 he4 hb hCore hc hcD heLarge hCount hG
  have hLarge := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hDenBound : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 458) ≤ 10 ^ (5509 - 2) := calc
    _ ≤ 2 ^ 16125 * (10 ^ 194 * 10 ^ 458) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by decide +kernel
  have hSeed : 122 * 10 ^ 458 * 10 ^ (6 * 5509) ≤ 11 ^ n.factorization 11 :=
    (by decide +kernel : 122 * 10 ^ 458 * 10 ^ (6 * 5509) ≤ (11 : ℕ) ^ 32182).trans
      (Nat.pow_le_pow_right (by decide) he)
  have hPower := core45_eleven_power_lt_of_five_large (a := 5509) h hS hm4 he4 hb hCore
    heLarge (by decide) (by decide) hDenBound hCount hG
    (core45_near_small_exterior_product_le_of_five_large h hS hm4 he4 hb hCore hc hcD hCount hLarge)
  exact hPower.not_ge hSeed

#print axioms core45_binary_folded_eleven_support_data_for_tail
#print axioms core45_binary_folded_eleven_support_data
#print axioms core45_eleven_power_lt_of_five_large
#print axioms core45_eleven_lt_38890_of_five_large
#print axioms core45_near_eleven_lt_32182_of_five_large

end OMA.Erdos1052Z11FiveLargeElevenRefinement
