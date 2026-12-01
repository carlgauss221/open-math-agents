import Erdos1052Z11NearEighteenSeedSupport
import Erdos1052OddIndexPowerDivisibility

namespace OMA.Erdos1052Z11NearEighteenLargeSeedProducts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenSeedSupport (core45_near_support_and_binary_budget_at_eighteen)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

private theorem eleven_base_dvd {e : ℕ} (he : e % 4 = 2) :
    122 ∣ 1 + (11 : ℕ) ^ e := by
  rw [Nat.add_comm 1]
  exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
    (pow_add_one_dvd_of_odd_index he (by decide : Odd 1) (one_dvd _))

/-- When the small exterior primes avoid both seeds, each normalized seed
equals the product of its large exterior prime factors. -/
theorem core45_large_seed_products_of_small_avoid {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    (∀ p ∈ S, ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e) →
      (∏ p ∈ B,p) = X ∧ (∏ p ∈ E,p) = Y := by
  intro P T S G m e X Y B E hNoSmall
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hDvd : X * Y ∣ ∏ p ∈ T,p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hX : (∏ p ∈ T.filter (fun p => p ∣ X),p) = X :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_right X Y).trans hDvd)
  have hY : (∏ p ∈ T.filter (fun p => p ∣ Y),p) = Y :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_left Y X).trans hDvd)
  have hGSupport (Z : ℕ) (hNo : ∀ p ∈ S, ¬ p ∣ Z) :
      (G.filter (fun p => p ∣ Z)) = T.filter (fun p => p ∣ Z) := by
    ext p
    simp only [G, Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1.1,hp.2⟩
    · exact fun ⟨hpT,hpD⟩ => ⟨⟨hpT,lt_of_not_ge
        (fun hpSmall => hNo p (Finset.mem_filter.mpr ⟨hpT,hpSmall⟩) hpD)⟩,hpD⟩
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd (eleven_base_dvd he4)
  have hB : B = T.filter (fun p => p ∣ X) :=
    hGSupport X (fun p hp hD => (hNoSmall p hp).1 (hD.trans hXRaw))
  have hE : E = T.filter (fun p => p ∣ Y) :=
    hGSupport Y (fun p hp hD => (hNoSmall p hp).2 (hD.trans hYRaw))
  exact ⟨hB.symm ▸ hX,hE.symm ▸ hY⟩

/-- Four nonseeds leave exactly two large binary divisors and one large
eleven divisor among the seven large exterior primes. -/
theorem core45_near_four_nonseeds_seed_counts {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card = 7 → N.card = 4 → B.card = 2 ∧ E.card = 1 := by
  intro P T G m e B E N hCount hG hN
  obtain ⟨hPart,hBE,hBN,hEN,hB,hE,_⟩ :=
    core45_near_support_and_binary_budget_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change G = (B ∪ E) ∪ N at hPart
  change 2 ≤ B.card at hB
  change 1 ≤ E.card at hE
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN,hEN⟩
  have hEq : B.card + E.card + N.card = 7 := calc
    _ = ((B ∪ E) ∪ N).card := by
      rw [Finset.card_union_of_disjoint hBEN,Finset.card_union_of_disjoint hBE]
    _ = G.card := congrArg Finset.card hPart.symm
    _ = 7 := hG
  change N.card = 4 at hN
  omega

/-- A nontrivial proper divisor of an odd half-index gives a nontrivial
proper divisor of the normalized eleven seed. -/
theorem eleven_half_prime_of_normalized_seed_prime {e : ℕ}
    (he4 : e % 4 = 2) (heLo : 6 ≤ e)
    (hPrime : Nat.Prime ((1 + (11 : ℕ) ^ e) / 122)) : (e / 2).Prime := by
  by_contra hNot
  let t := e / 2
  let d := t.minFac
  have hdPrime : d.Prime := Nat.minFac_prime (by omega : t ≠ 1)
  have hdDvd : d ∣ t := Nat.minFac_dvd t
  have htPos : 0 < t := by omega
  have hdLt : d < t := lt_of_le_of_ne (Nat.le_of_dvd htPos hdDvd) (fun hEq => by
    have htPrime : t.Prime := hEq ▸ hdPrime
    exact hNot htPrime)
  have hdOdd : Odd d := hdPrime.odd_of_ne_two (fun hEq =>
    show False from (show ¬ 2 ∣ t by omega) (hEq ▸ hdDvd))
  have hd4 : (2 * d) % 4 = 2 := by
    have hOdd := Nat.odd_iff.mp hdOdd
    omega
  have hDouble : t * 2 = e := by omega
  have hdE : d ∣ e := hDouble ▸ hdDvd.trans (dvd_mul_right t 2)
  have hRaw : 1 + (11 : ℕ) ^ (2 * d) ∣ 1 + 11 ^ e := by
    simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 hdOdd hdE
  let Yd : ℕ := (1 + 11 ^ (2 * d)) / 122
  let Y : ℕ := (1 + 11 ^ e) / 122
  have hYdDvd : Yd ∣ Y := Nat.div_dvd_div (eleven_base_dvd hd4) hRaw
  have hYdLo : 1 < Yd := (Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
    (((by decide : 2 * 122 ≤ (11 : ℕ) ^ 4).trans (Nat.pow_le_pow_right (by decide)
      (show 4 ≤ 2 * d by have := hdPrime.two_le; omega))).trans (Nat.le_add_left _ 1))
  have hYdHi : Yd < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    change 122 * ((1 + 11 ^ (2 * d)) / 122) < 122 * ((1 + 11 ^ e) / 122)
    rw [Nat.mul_div_cancel' (eleven_base_dvd hd4), Nat.mul_div_cancel' (eleven_base_dvd he4)]
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by omega)) _
  rcases (Nat.dvd_prime hPrime).mp hYdDvd with hEq | hEq
  · exact hYdLo.ne' hEq
  · exact hYdHi.ne hEq

/-- With all small primes outside the seeds, four large nonseeds force
both the normalized eleven seed and its half-index to be prime. -/
theorem core45_near_eleven_seed_prime_of_four_nonseeds {n b c : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card = 7 → N.card = 4 →
      (∀ p ∈ S, ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e) →
      Nat.Prime ((1 + 11 ^ e) / 122) ∧ (e / 2).Prime := by
  intro P T S G m e N hCount hG hN hNoSmall
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  have hECard : E.card = 1 :=
    (core45_near_four_nonseeds_seed_counts h hS hm4 he4 hb hCore hc hcD hCount hG hN).2
  have hY : (∏ p ∈ E,p) = Y :=
    (core45_large_seed_products_of_small_avoid h hS hm4 he4 hb hCore hNoSmall).2
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hECard
  have hyMem : y ∈ E := hy.symm ▸ Finset.mem_singleton_self y
  have hyP : y ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hyMem).1).1).1
  have hyPrime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hyP))
  rw [hy,Finset.prod_singleton] at hY
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have hYPrime : Y.Prime := hY ▸ hyPrime
  exact ⟨hYPrime,eleven_half_prime_of_normalized_seed_prime he4 (by omega) hYPrime⟩

#print axioms core45_large_seed_products_of_small_avoid
#print axioms core45_near_four_nonseeds_seed_counts
#print axioms eleven_half_prime_of_normalized_seed_prime
#print axioms core45_near_eleven_seed_prime_of_four_nonseeds

end OMA.Erdos1052Z11NearEighteenLargeSeedProducts
