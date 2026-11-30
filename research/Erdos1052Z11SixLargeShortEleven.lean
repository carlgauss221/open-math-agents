import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11ShortElevenSupportSmall
import Erdos1052Z11NearShortElevenSixLarge
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11Core45ExteriorParity

namespace OMA.Erdos1052Z11SixLargeShortEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11FarSmallExteriorProduct (shortElevenExteriorProductCap core45_far_small_product_bounds)
open OMA.Erdos1052Z11ShortElevenSupportSmall (core45_short_eleven_support_small)
open OMA.Erdos1052Z11NearShortElevenSixLarge (core45_near_six_large_short_eleven)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2200

private theorem far_first_no_short_eleven_quotient :
    ∀ b ∈ partners, ∀ p ∈ farFirsts b,
      ¬ p ∣ (1 + 11 ^ (382 : ℕ)) / 122 ∧ ¬ p ∣ (1 + 11 ^ (386 : ℕ)) / 122 := by
  decide +kernel

private theorem short_eleven_quotients_above_prefix_cap :
    shortElevenExteriorProductCap < (1 + 11 ^ 382) / 122 ∧
      shortElevenExteriorProductCap < (1 + 11 ^ 386) / 122 := by
  decide +kernel

/-- The short eleven seed needs a large exterior factor in a far profile. -/
theorem core45_far_six_large_short_eleven {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let R := T.filter (fun p => p ∣ Y)
  change T.card ≤ 18 → 6 ≤ G.card
  intro hCount
  by_contra! hFew
  have hGCount : G.card ≤ 5 := by omega
  have hRS : R ⊆ S :=
    core45_short_eleven_support_small h hS hm4 he4 hb hCore hAbsent heShort hCount hGCount
  obtain ⟨p, _, hpFirst, hCap, _⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  have hNoY : ¬ p ∣ Y := by
    have hpCases := far_first_no_short_eleven_quotient b hb p hpFirst
    dsimp only [Y]
    rcases heShort with he | he
    · rw [he]
      exact hpCases.1
    · rw [he]
      exact hpCases.2
  have hGap : shortElevenExteriorProductCap < Y := by
    dsimp only [Y]
    rcases heShort with he | he
    · rw [he]
      exact short_eleven_quotients_above_prefix_cap.1
    · rw [he]
      exact short_eleven_quotients_above_prefix_cap.2
  have hPrime (q : ℕ) (hq : q ∈ T) : q.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hq).1))
  have hRS' : R ⊆ S.erase p := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨fun hEq =>
      hNoY (hEq ▸ (Finset.mem_filter.mp hq).2), hRS hq⟩
  have hYDiv : Y ∣ ∏ q ∈ T, q :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hRProd : (∏ q ∈ R, q) = Y := prime_divisor_filter_product_eq hPrime hYDiv
  have hProd : (∏ q ∈ R, q) ≤ ∏ q ∈ S.erase p, q :=
    Finset.prod_le_prod_of_subset_of_one_le hRS' (fun _ _ => Nat.zero_le _) (fun q hq _ =>
      (hPrime q (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase hq))).pos)
  exact hGap.not_ge (hRProd ▸ hProd.trans hCap)

/-- Either core at a short eleven exponent needs at least six large exteriors. -/
theorem core45_six_large_short_eleven {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  dsimp only
  intro hCount
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨H, hH, hCard, hBig⟩ :=
      core45_near_six_large_short_eleven h hS hm4 he4 hb hCore hc hcD heShort hCount
    rw [← hCard]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨hH hp, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hBig p hp)⟩
  · exact core45_far_six_large_short_eleven h hS hm4 he4 hb hCore
      (fun c hc hcD => hNear ⟨c, hc, hcD⟩) heShort hCount

/-- Five large exteriors force the high eleven-exponent branch. -/
theorem core45_eleven_ge_838_of_five_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 → 838 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hGCount
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he
  · have hSix := core45_six_large_short_eleven h hS hm4 he4 hb hCore (Or.inl he) hCount
    omega
  · have hSix := core45_six_large_short_eleven h hS hm4 he4 hb hCore (Or.inr he) hCount
    omega
  · exact he

/-- At a short exponent, five large exteriors require at least twenty exteriors in total. -/
theorem core45_twenty_exteriors_short_eleven_of_five_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 → 20 ≤ T.card := by
  dsimp only
  intro hGCount
  by_contra! hCount
  have hEven := core45_even_exterior_card h hS hm4 he4 hb hCore
  have hSix := core45_six_large_short_eleven h hS hm4 he4 hb hCore heShort (by omega)
  omega

#print axioms core45_far_six_large_short_eleven
#print axioms core45_six_large_short_eleven
#print axioms core45_eleven_ge_838_of_five_large
#print axioms core45_twenty_exteriors_short_eleven_of_five_large

end OMA.Erdos1052Z11SixLargeShortEleven
