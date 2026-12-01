import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052OddIndexPowerDivisibility

namespace OMA.Erdos1052Z11SixLargeElevenWeightBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

private theorem eleven_successor_weight_le_350_of_product {S : Finset ℕ}
    (hCard : S.card ≤ 12) (hPos : ∀ p ∈ S, 0 < p)
    (hProd : (∏ p ∈ S, p) ≤ 10 ^ 361) :
    (∑ p ∈ S, padicValNat 11 (p + 1)) ≤ 350 := by
  have hDvd : (11 : ℕ) ^ (∑ p ∈ S, padicValNat 11 (p + 1)) ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum S (fun p => padicValNat 11 (p + 1)) (11 : ℕ)]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hBound : (∏ p ∈ S, (p + 1)) < 11 ^ 351 := calc
    _ ≤ ∏ p ∈ S, 2 * p :=
      Finset.prod_le_prod' fun p hp => by have := hPos p hp; omega
    _ = (2 : ℕ) ^ S.card * ∏ p ∈ S, p := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (2 : ℕ) ^ 12 * 10 ^ 361 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hCard) hProd
    _ < 11 ^ 351 := by decide +kernel
  have hPositive : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  by_contra! hLarge
  have hLower : (11 : ℕ) ^ 351 ≤ 11 ^ (∑ p ∈ S, padicValNat 11 (p + 1)) :=
    Nat.pow_le_pow_right (by decide) hLarge
  exact hBound.not_ge (hLower.trans (Nat.le_of_dvd hPositive hDvd))

private theorem eleven_successor_weight_le_348_of_cofactor {e y d : ℕ}
    (hy : 0 < y) (hd : 0 < d) (hCap : d ≤ 10 ^ 361)
    (hRaw : 1 + 11 ^ e = 122 * y * d) :
    padicValNat 11 (y + 1) ≤ 348 := by
  let j := padicValNat 11 (y + 1)
  have hDvd : (11 : ℕ) ^ j ∣ y + 1 := pow_padicValNat_dvd
  have hyCap : y + 1 ≤ 11 ^ e := by
    have hScale : 122 * y ≤ 1 + 11 ^ e := hRaw.symm ▸ Nat.le_mul_of_pos_right _ hd
    omega
  have hj : j ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    ((Nat.le_of_dvd (Nat.succ_pos y) hDvd).trans hyCap)
  have hSum : (122 * d) * (y + 1) = 11 ^ e + (122 * d + 1) := by
    calc
      _ = 122 * y * d + 122 * d := by rw [Nat.mul_add, mul_one]; ac_rfl
      _ = _ := by rw [← hRaw]; ac_rfl
  have hRest : (11 : ℕ) ^ j ∣ 122 * d + 1 := by
    apply (Nat.dvd_add_right (Nat.pow_dvd_pow 11 hj)).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd _
  have hSmall : 122 * d + 1 < 11 ^ 349 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 122 hCap) 1).trans_lt (by decide +kernel)
  by_contra! hLarge
  exact hSmall.not_ge ((Nat.pow_le_pow_right (by decide) hLarge).trans
    (Nat.le_of_dvd (Nat.succ_pos _) hRest))

/-- The small exterior primes contribute at most 350 to the eleven
valuation of the successor product in either core profile. -/
theorem core45_small_eleven_successor_weight_le_350 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (∑ p ∈ S, padicValNat 11 (p + 1)) ≤ 350 := by
  intro P T S hCount
  obtain ⟨hCard, hProd⟩ := core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount
  refine eleven_successor_weight_le_350_of_product hCard (fun p hp => ?_) hProd
  have hpP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  exact (Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))).pos

/-- The normalized eleven seed has a small cofactor at its unique large
prime, and the valuation of that prime's successor is at most 348. -/
theorem core45_single_large_eleven_seed_successor_bounds {n b y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → (G.filter (fun p => p ∣ Y)).card = 1 → y ∈ G → y ∣ Y →
      ∃ d : ℕ, Y = y * d ∧ 0 < d ∧ d ∣ (∏ p ∈ S, p) ∧ d ≤ 10 ^ 361 ∧
        padicValNat 11 (y + 1) ≤ 348 := by
  intro P T S G e Y hCount hYCard hyG hyY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  let H := T.filter (fun p => p ∣ Y)
  let D := H.erase y
  have hyT := (Finset.mem_filter.mp hyG).1
  have hyH : y ∈ H := Finset.mem_filter.mpr ⟨hyT, hyY⟩
  have hySupport : y ∈ G.filter (fun p => p ∣ Y) := Finset.mem_filter.mpr ⟨hyG, hyY⟩
  have hSingle : G.filter (fun p => p ∣ Y) = {y} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hYCard
    have hyz := Finset.mem_singleton.mp (hz ▸ hySupport)
    subst z
    exact hz
  have hDSub : D ⊆ S := by
    intro p hp
    obtain ⟨hpNe, hpH⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hpH
    refine Finset.mem_filter.mpr ⟨hpT, ?_⟩
    by_contra! hpLarge
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, hpLarge⟩
    have hpSeed : p ∈ G.filter (fun p => p ∣ Y) := Finset.mem_filter.mpr ⟨hpG, hpY⟩
    exact hpNe (Finset.mem_singleton.mp (hSingle ▸ hpSeed))
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYProd : (∏ p ∈ H, p) = Y := prime_divisor_filter_product_eq hPrime hYDiv
  let d := ∏ p ∈ D, p
  have hEq : Y = y * d := hYProd.symm.trans (Finset.mul_prod_erase H id hyH).symm
  have hdPos : 0 < d := Finset.prod_pos fun p hp =>
    (hPrime p (Finset.mem_filter.mp (hDSub hp)).1).pos
  have hdDvd : d ∣ ∏ p ∈ S, p := Finset.prod_dvd_prod_of_subset D S id hDSub
  have hSmall := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hSPos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
    (hPrime p (Finset.mem_filter.mp hp).1).pos
  have hdCap : d ≤ 10 ^ 361 := (Nat.le_of_dvd hSPos hdDvd).trans hSmall
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw : 1 + 11 ^ e = 122 * y * d := calc
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = _ := by rw [hEq, Nat.mul_assoc]
  exact ⟨d, hEq, hdPos, hdDvd, hdCap, eleven_successor_weight_le_348_of_cofactor
    (hPrime y hyT).pos hdPos hdCap hRaw⟩

#print axioms core45_small_eleven_successor_weight_le_350
#print axioms core45_single_large_eleven_seed_successor_bounds

end OMA.Erdos1052Z11SixLargeElevenWeightBounds
